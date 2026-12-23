package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"maps"
	"os"
	"os/signal"
	"path"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"syscall"
	"time"
)

// The survey runs a goproof-native binary once on every file of a pinned
// corpus and compares each run with upstream's annotations.
//
// Every file has its own bundle and receipt under OUT/rows. Resuming reuses a
// row only if its receipt names the same file, options and verifier. The final
// bundle, OUT/survey.json, is always assembled anew from rows whose receipts
// hold, and compared anew, so a change of the comparison needs no new runs.

const (
	regressions = "src/test/resources/regressions"
	// of every .gobra and .go file below regressions in Gobra v26.09, as
	// "sha256  path\n" in byte order of the paths
	upstreamTreeSHA256  = "7d7163fc0a7fbb59b32211cb24143b155e2cf14db62415342af6879f9c3fa3e8"
	upstreamTreeFiles   = 1213
	upstreamActiveGobra = 1182
	upstreamActiveGo    = 11
	negativeRoot        = "docs/parity-lanes/review/negative"
)

type surveyFile struct {
	Path   string
	SHA256 string
	src    []byte
	expect expectation
}

func (f surveyFile) input() receiptInput { return receiptInput{f.Path, f.SHA256} }

// surveyCorpus is a tree of files. Imports are read from it too, so the digest
// of the whole tree is one of the options of every run.
type surveyCorpus struct {
	root   string // absolute
	files  []surveyFile
	digest string
}

// readTree reads every .gobra and .go file below root.
func readTree(root string) (surveyCorpus, error) {
	root, err := filepath.Abs(root)
	if err != nil {
		return surveyCorpus{}, err
	}
	c := surveyCorpus{root: root}
	err = fs.WalkDir(os.DirFS(root), ".", func(p string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() || path.Ext(p) != ".gobra" && path.Ext(p) != ".go" {
			return err
		}
		if !d.Type().IsRegular() {
			return fmt.Errorf("%s is not a regular file", p)
		}
		src, err := os.ReadFile(filepath.Join(root, filepath.FromSlash(p)))
		if err != nil {
			return err
		}
		x, err := expected(src)
		if err != nil {
			return fmt.Errorf("%s: %w", p, err)
		}
		c.files = append(c.files, surveyFile{Path: p, SHA256: sha256Hex(src), src: src, expect: x})
		return nil
	})
	if err != nil {
		return c, err
	}
	slices.SortFunc(c.files, func(a, b surveyFile) int { return strings.Compare(a.Path, b.Path) })
	var list strings.Builder
	for _, f := range c.files {
		list.WriteString(f.SHA256 + "  " + f.Path + "\n")
	}
	c.digest = sha256Hex([]byte(list.String()))
	return c, nil
}

// listed selects the active files named in a list file, in the list's order:
// one path below the corpus root per line, its first tab-separated field,
// with lines that start with # skipped. The second field, the lane to ask
// about a wrong verdict, is read by people, not by the survey. A path that
// is not an active file, or one named twice, refuses the list.
func listed(name string, active []surveyFile) ([]surveyFile, error) {
	data, err := os.ReadFile(name)
	if err != nil {
		return nil, err
	}
	byPath := make(map[string]surveyFile, len(active))
	for _, f := range active {
		byPath[f.Path] = f
	}
	var out []surveyFile
	seen := map[string]bool{}
	for _, line := range strings.Split(string(data), "\n") {
		line = strings.TrimRight(line, "\r")
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		p, _, _ := strings.Cut(line, "\t")
		p = strings.TrimSpace(p)
		f, ok := byPath[p]
		if !ok {
			return nil, fmt.Errorf("%s: %s is not an active file of the corpus", name, p)
		}
		if seen[p] {
			return nil, fmt.Errorf("%s: %s is listed twice", name, p)
		}
		seen[p] = true
		out = append(out, f)
	}
	if len(out) == 0 {
		return nil, fmt.Errorf("%s lists no file", name)
	}
	return out, nil
}

// active drops the files that upstream ignores.
func (c surveyCorpus) active() []surveyFile {
	return slices.DeleteFunc(slices.Clone(c.files), func(f surveyFile) bool { return f.expect.Ignored })
}

func loadUpstream(upstream string) (surveyCorpus, error) {
	c, err := readTree(filepath.Join(upstream, filepath.FromSlash(regressions)))
	if err != nil {
		return c, err
	}
	if len(c.files) != upstreamTreeFiles || c.digest != upstreamTreeSHA256 {
		return c, fmt.Errorf("%s is not the pinned corpus: %d files, sha256 %s", c.root, len(c.files), c.digest)
	}
	count := map[string]int{}
	for _, f := range c.active() {
		count[path.Ext(f.Path)]++
	}
	if count[".gobra"] != upstreamActiveGobra || count[".go"] != upstreamActiveGo {
		return c, fmt.Errorf("%d active .gobra and %d active .go files", count[".gobra"], count[".go"])
	}
	return c, nil
}

// negativeControl is a wrong variant of an upstream file. Its annotations are
// ours, reasoned from the change; upstream has not judged it.
type negativeControl struct {
	File          string `json:"file"`
	SHA256        string `json:"sha256"`
	DerivedFrom   string `json:"derived_from"`
	DerivedSHA256 string `json:"derived_sha256"`
	Wrong         string `json:"wrong,omitempty"`
	Support       bool   `json:"support,omitempty"` // only imported by a control; not run
}

// loadNegative reads the controls and checks that the manifest lists exactly
// the files there and that each original is the upstream file it says.
func loadNegative(root string, upstream surveyCorpus) (surveyCorpus, error) {
	c, err := readTree(root)
	if err != nil {
		return c, err
	}
	data, err := os.ReadFile(filepath.Join(root, "manifest.json"))
	if err != nil {
		return c, err
	}
	var controls []negativeControl
	if err := json.Unmarshal(data, &controls); err != nil {
		return c, err
	}
	originals, listed := map[string]string{}, map[string]negativeControl{}
	for _, f := range upstream.files {
		originals[f.Path] = f.SHA256
	}
	for _, k := range controls {
		if (k.Wrong == "") != k.Support || k.SHA256 == "" || k.DerivedSHA256 == "" || originals[k.DerivedFrom] != k.DerivedSHA256 || listed[k.File].File != "" {
			return c, fmt.Errorf("invalid negative control %s", k.File)
		}
		listed[k.File] = k
	}
	if len(c.files) == 0 || len(c.files) != len(listed) {
		return c, fmt.Errorf("%d negative controls, %d listed", len(c.files), len(listed))
	}
	for i := range c.files {
		f := &c.files[i]
		k := listed[f.Path]
		if k.SHA256 != f.SHA256 || f.expect.Ignored || (len(f.expect.Annotations) == 0) != k.Support {
			return c, fmt.Errorf("negative control %s is not as listed or has no annotation", f.Path)
		}
		f.expect.Ignored = k.Support
	}
	return c, nil
}

// surveyOptions is everything besides the file and the verifier that can change
// an observation. The number of parallel jobs is not in it: load can only turn
// a decision into an undecided one.
type surveyOptions struct {
	Protocol     int    `json:"protocol"`
	Command      string `json:"command"`
	SolveTimeout string `json:"solve_timeout"`
	WallTimeout  string `json:"wall_timeout"`
	MemoryBytes  int64  `json:"memory_bytes"`
	Sampling     string `json:"memory_sampling"`
	TreeSHA256   string `json:"tree_sha256"`
	Comparer     string `json:"comparer_sha256,omitempty"` // the final bundle only
}

func (o surveyOptions) digest() string {
	b, err := json.Marshal(o)
	if err != nil {
		panic(err) // strings and numbers only
	}
	return sha256Hex(b)
}

// surveyRow is one file of the final bundle.
type surveyRow struct {
	comparison
	Expected    string       `json:"expected"`
	Annotations []annotation `json:"annotations"`
	Ended       string       `json:"ended,omitempty"`
	Exit        int          `json:"exit"`
	Seconds     float64      `json:"seconds"`
	PeakMiB     int64        `json:"peak_mib"`
}

type survey struct {
	corpus   surveyCorpus
	files    []surveyFile
	out      string
	verifier string // a private copy
	decider  string // its sha256
	options  surveyOptions
	bounds   bounds
}

func (s *survey) bundle(f surveyFile) string {
	return filepath.Join(s.out, "rows", filepath.FromSlash(f.Path)+".json")
}

func (s *survey) row(f surveyFile) (observation, error) {
	ds, err := consume[observation](s.bundle(f), []receiptInput{f.input()}, s.options.digest(), s.decider)
	if err != nil {
		return observation{}, err
	}
	return ds[0].Value, nil
}

// run decides f and commits its row.
func (s *survey) run(ctx context.Context, f surveyFile) error {
	bundle := s.bundle(f)
	if err := os.MkdirAll(filepath.Dir(bundle), 0o755); err != nil {
		return err
	}
	if err := withdraw(bundle); err != nil {
		return err
	}
	o, err := observe(ctx, s.verifier, filepath.Join(s.corpus.root, filepath.FromSlash(f.Path)), filepath.Dir(s.verifier), s.bounds)
	if err != nil {
		return err
	}
	if o.SHA256 != f.SHA256 {
		return fmt.Errorf("%s changed during the survey", f.Path)
	}
	if err := o.version(); err != nil {
		return err
	}
	return commit(bundle, []decision[observation]{{f.Path, f.SHA256, o}}, s.options.digest(), s.decider)
}

// runAll decides the files with the given number of workers. It stops at the
// first failure of the survey itself; a crash of the verifier is not one.
func (s *survey) runAll(ctx context.Context, files []surveyFile, jobs int, progress io.Writer) error {
	ctx, cancel := context.WithCancelCause(ctx)
	defer cancel(nil)
	queue := make(chan surveyFile)
	var mu sync.Mutex
	var wg sync.WaitGroup
	done := 0
	for range jobs {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for f := range queue {
				if err := s.run(ctx, f); err != nil {
					cancel(fmt.Errorf("%s: %w", f.Path, err))
					return
				}
				mu.Lock()
				if done++; done%50 == 0 || done == len(files) {
					_, _ = fmt.Fprintf(progress, "%d/%d run\n", done, len(files))
				}
				mu.Unlock()
			}
		}()
	}
feed:
	for _, f := range files {
		select {
		case queue <- f:
		case <-ctx.Done():
			break feed
		}
	}
	close(queue)
	wg.Wait()
	return context.Cause(ctx)
}

// assemble compares every file. A file without a valid row is undecided.
func (s *survey) assemble() []decision[surveyRow] {
	out := make([]decision[surveyRow], 0, len(s.files))
	for _, f := range s.files {
		r := surveyRow{Expected: f.expect.kind(), Annotations: f.expect.Annotations}
		if o, err := s.row(f); err != nil {
			r.comparison = comparison{Class: classUndecided, Cause: "receipt", Detail: err.Error()}
		} else {
			r.comparison = compareRun(f.Path, f.src, f.expect, o)
			r.Ended, r.Exit, r.Seconds, r.PeakMiB = o.Ended, o.Exit, o.Seconds, o.PeakMiB
		}
		out = append(out, decision[surveyRow]{f.Path, f.SHA256, r})
	}
	return out
}

// summarize writes the counts, and every row that is wrong. It reports whether
// all files agree and whether any row is wrong.
func summarize(w io.Writer, rows []decision[surveyRow]) (all, wrong bool, err error) {
	var b bytes.Buffer
	all = len(rows) != 0
	for _, ext := range []string{".gobra", ".go"} {
		total, falseProofs := 0, 0
		class, cause, table := map[string]int{}, map[string]int{}, map[string]int{}
		for _, r := range rows {
			if path.Ext(r.Label) != ext {
				continue
			}
			total++
			class[r.Value.Class]++
			table[r.Value.Expected+" "+r.Value.Class]++
			if r.Value.Cause != "" {
				cause[r.Value.Class+" "+r.Value.Cause]++
			}
			if r.Value.FalseProof {
				falseProofs++
			}
			all = all && r.Value.Class == classAgree && !r.Value.FalseProof
		}
		if total == 0 {
			continue
		}
		fmt.Fprintf(&b, "%s files %d: agree %d, disagree %d, undecided %d, crashed %d; false proofs %d\n",
			ext, total, class[classAgree], class[classDisagree], class[classUndecided], class[classCrashed], falseProofs)
		for _, k := range slices.Sorted(maps.Keys(table)) {
			fmt.Fprintf(&b, "  expected %s: %d\n", k, table[k])
		}
		for _, k := range slices.Sorted(maps.Keys(cause)) {
			fmt.Fprintf(&b, "  cause %s: %d\n", k, cause[k])
		}
	}
	for _, r := range rows {
		if v := r.Value; v.FalseProof || v.Class == classDisagree || v.Class == classCrashed {
			wrong = true
			mark := v.Class
			if v.FalseProof {
				mark = "FALSE PROOF"
			}
			fmt.Fprintf(&b, "%s %s: %s\n", mark, r.Label, v.Detail)
		}
	}
	_, err = b.WriteTo(w)
	return all, wrong, err
}

const surveyUsage = `usage: goproof-parity survey -verifier BIN -upstream DIR -out DIR [flags]
Runs BIN package on every active file of the pinned Gobra regressions tree and
compares with upstream's annotations. The same command again continues where the
last one stopped. Exit 0: every file agrees; 1: not all do; 2: the survey failed.
With -negative it runs the wrong variants instead. Exit 0 then means that none
was proved, none crashed and none was refuted anywhere but where it is wrong.
With -files FILE only the files it lists are surveyed, in its order: its lines
that do not start with # name a file by their first tab-separated field.
`

func runSurvey(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fail := func(err error) int {
		_, _ = fmt.Fprintln(stderr, "goproof-parity survey:", err)
		return 2
	}
	fl := flag.NewFlagSet("goproof-parity survey", flag.ContinueOnError)
	fl.SetOutput(stderr)
	fl.Usage = func() {
		_, _ = io.WriteString(stderr, surveyUsage)
		fl.PrintDefaults()
	}
	verifier := fl.String("verifier", "", "goproof-native binary to survey")
	upstream := fl.String("upstream", "", "copy of Gobra v26.09 with "+regressions)
	out := fl.String("out", "", "directory of the results; kept between runs")
	negative := fl.Bool("negative", false, "run the negative controls instead of the upstream files")
	controls := fl.String("controls", negativeRoot, "directory of the negative controls")
	match := fl.String("match", "", "run only files whose path matches this regular expression; the others keep their rows")
	filesList := fl.String("files", "", "survey only the files this list names, in its order (see inventory FIRST_RUN.txt)")
	assembleOnly := fl.Bool("assemble", false, "run nothing; compare the rows that are there")
	jobs := fl.Int("jobs", 1, "files run at the same time")
	solve := fl.Duration("solve-timeout", 10*time.Second, "the verifier's own budget for one file, at most one minute")
	wall := fl.Duration("timeout", 30*time.Second, "wall clock for one file; must exceed -solve-timeout")
	memory := fl.Int64("memory", 2048, "resident memory for one file, in MiB")
	if err := fl.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	if *filesList != "" && (*match != "" || *negative) {
		return fail(fmt.Errorf("-files does not combine with -match or -negative"))
	}
	if fl.NArg() != 0 || *verifier == "" || *upstream == "" || *out == "" || *jobs < 1 || *jobs > runtime.NumCPU() ||
		*solve <= 0 || *solve > time.Minute || *wall <= *solve || *memory < 64 || *memory > 1<<20 {
		fl.Usage()
		return 2
	}
	selected, err := regexp.Compile(*match)
	if err != nil {
		return fail(err)
	}
	load := func() (surveyCorpus, error) {
		c, err := loadUpstream(*upstream)
		if err == nil && *negative {
			c, err = loadNegative(*controls, c)
		}
		return c, err
	}
	corpus, err := load()
	if err != nil {
		return fail(err)
	}
	s := &survey{corpus: corpus, files: corpus.active(), bounds: bounds{*solve, *wall, *memory << 20, 100 * time.Millisecond}}
	if *filesList != "" {
		if s.files, err = listed(*filesList, s.files); err != nil {
			return fail(err)
		}
	}
	if s.out, err = filepath.Abs(*out); err != nil {
		return fail(err)
	}
	if inside(s.out, corpus.root) {
		return fail(fmt.Errorf("the results may not be written into the corpus"))
	}
	if err := os.MkdirAll(s.out, 0o755); err != nil {
		return fail(err)
	}
	// One survey at a time in a directory; the lock ends with the process.
	lock, err := os.OpenFile(filepath.Join(s.out, "lock"), os.O_CREATE|os.O_RDWR, 0o644)
	if err != nil {
		return fail(err)
	}
	defer func() { _ = lock.Close() }()
	if err := syscall.Flock(int(lock.Fd()), syscall.LOCK_EX|syscall.LOCK_NB); err != nil {
		return fail(fmt.Errorf("another survey is writing to %s", s.out))
	}
	final := filepath.Join(s.out, "survey.json")
	if err := withdraw(final); err != nil {
		return fail(err)
	}
	// A private copy, so that a rebuild during the survey changes nothing.
	binary, err := os.ReadFile(*verifier)
	if err != nil {
		return fail(err)
	}
	private, err := os.MkdirTemp(s.out, ".verifier-")
	if err != nil {
		return fail(err)
	}
	defer func() { _ = os.RemoveAll(private) }()
	s.verifier, s.decider = filepath.Join(private, "goproof-native"), sha256Hex(binary)
	if err := os.WriteFile(s.verifier, binary, 0o700); err != nil {
		return fail(err)
	}
	s.options = surveyOptions{Protocol: 1, Command: "package -solve-timeout D -report R FILE", SolveTimeout: solve.String(),
		WallTimeout: wall.String(), MemoryBytes: s.bounds.Memory, Sampling: s.bounds.Sample.String(), TreeSHA256: corpus.digest}

	var todo []surveyFile
	for _, f := range s.files {
		// A row whose report is of another version is run again, and run stops the
		// survey, since the same verifier writes the same version.
		if o, err := s.row(f); (err != nil || o.version() != nil) && !*assembleOnly && selected.MatchString(f.Path) {
			todo = append(todo, f)
		}
	}
	_, _ = fmt.Fprintf(stderr, "%d files, %d to run, verifier sha256 %s\n", len(s.files), len(todo), s.decider)
	ctx, stop := signal.NotifyContext(ctx, os.Interrupt, syscall.SIGTERM, syscall.SIGHUP)
	defer stop()
	if err := s.runAll(ctx, todo, *jobs, stderr); err != nil {
		return fail(fmt.Errorf("stopped, and finished rows are kept: %w", err))
	}
	if again, err := load(); err != nil || again.digest != corpus.digest {
		return fail(errors.Join(errors.New("the corpus changed during the survey; delete the results"), err))
	}
	self, err := os.Executable()
	if err != nil {
		return fail(err)
	}
	comparer, err := os.ReadFile(self)
	if err != nil {
		return fail(err)
	}
	rows := s.assemble()
	options := s.options
	options.Comparer = sha256Hex(comparer)
	described, err := json.MarshalIndent(options, "", " ")
	if err != nil {
		return fail(err)
	}
	if err := writeSynced(filepath.Join(s.out, "options.json"), append(described, '\n')); err != nil {
		return fail(err)
	}
	if err := commit(final, rows, options.digest(), s.decider); err != nil {
		return fail(err)
	}
	all, wrong, err := summarize(stdout, rows)
	switch {
	case err != nil:
		return fail(err)
	case all, *negative && !wrong:
		return 0
	}
	return 1
}

func inside(name, dir string) bool {
	rel, err := filepath.Rel(dir, name)
	return err == nil && rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator))
}
