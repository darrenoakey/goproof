package main

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"os/signal"
	"path/filepath"
	"regexp"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"
)

// v2: named-integer arithmetic guard (namedint.go); v1 entries were proved
// without it and are never reused.
const cacheSchema = "goproof-cache-v2"

// Toolchain pins the exact prover stack. Its ID enters every cache key, so a
// different Gobra jar, JVM or Z3 never reuses a proof.
type Toolchain struct {
	Java  string `json:"java"`
	Gobra string `json:"gobra"`
	Z3    string `json:"z3"`
	ID    string `json:"id"`
	Desc  string `json:"desc"`
}

func LoadToolchain(path string) (*Toolchain, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("toolchain config: %v", err)
	}
	var tc Toolchain
	if err := json.Unmarshal(data, &tc); err != nil {
		return nil, fmt.Errorf("toolchain config %s: %v", path, err)
	}
	if tc.Java == "" || tc.Gobra == "" || tc.Z3 == "" {
		return nil, fmt.Errorf("toolchain config %s: java, gobra and z3 are all required", path)
	}
	jar, err := fileSHA(tc.Gobra)
	if err != nil {
		return nil, err
	}
	jv, err := exec.Command(tc.Java, "-version").CombinedOutput()
	if err != nil {
		return nil, fmt.Errorf("java -version: %v", err)
	}
	zv, err := exec.Command(tc.Z3, "--version").CombinedOutput()
	if err != nil {
		return nil, fmt.Errorf("z3 --version: %v", err)
	}
	javaLine := strings.SplitN(strings.TrimSpace(string(jv)), "\n", 3)
	tc.Desc = fmt.Sprintf("gobra-jar=%s… java=%s z3=%s", jar[:12], strings.Join(javaLine[:min(2, len(javaLine))], " / "), strings.TrimSpace(string(zv)))
	h := sha256.Sum256([]byte(jar + "\x00" + string(jv) + "\x00" + string(zv)))
	tc.ID = hex.EncodeToString(h[:])
	return &tc, nil
}

// ProverConfig bounds every prover run. Semantics-bearing flags (Overflow)
// enter the cache key; resource limits do not, because a found proof stays a
// proof however long it took.
type ProverConfig struct {
	Overflow       bool
	PackageTimeout time.Duration
	Deadline       time.Duration
	HeapMB         int
	Nice           int
	Jobs           int
	MaxLoadPerCPU  float64
}

func (c ProverConfig) semantics() string {
	return fmt.Sprintf("overflow=%v %s", c.Overflow, namedIntPolicy)
}

// StageObligation produces the files Gobra sees for one obligation: the target
// keeps its body; every other proved or assumed function keeps only its
// contract (modular verification); anything else is removed, so a call into
// unspecified code fails instead of being silently trusted. Removed text is
// replaced by its newlines, keeping every line number identical to the source.
// With ty set, arithmetic on defined integer types in the target body and in
// package-level var initializers is rewritten (see namedIntPolicy) and the
// staged copy is re-typed and re-scanned; any shape that cannot be guarded
// returns an error and the obligation is refused.
func StageObligation(src *Source, m *Manifest, target string, ty *Typed) (map[string][]byte, int, error) {
	out := map[string][]byte{}
	guards := 0
	var refused []string
	for _, f := range src.Order {
		var edits []edit
		for _, fi := range src.Funcs {
			if fi.File != f || fi.Key == target {
				continue
			}
			a, b := fi.DeclStart, fi.DeclEnd
			if m.ObligationFor(fi.Key) != nil || m.AssumptionFor(fi.Key) != nil {
				if !fi.HasBody {
					continue
				}
				a, b = fi.BodyStart, fi.BodyEnd
			}
			nl := strings.Repeat("\n", bytes.Count(src.Files[f][a:b], []byte("\n")))
			edits = append(edits, edit{at: a, end: b, text: nl, cat: 1})
		}
		if ty != nil {
			var tfi *FuncInfo
			if t := src.Funcs[target]; t != nil && t.File == f {
				tfi = t
			}
			ge, g, r := ty.guardEdits(f, src.Files[f], tfi)
			edits = append(edits, ge...)
			guards += g
			refused = append(refused, r...)
		}
		for i := range edits {
			edits[i].seq = i
		}
		out[f] = applyEdits(src.Files[f], edits)
	}
	if len(refused) > 0 {
		return nil, guards, fmt.Errorf("named-int: refused, cannot guard %d operation(s): %s", len(refused), strings.Join(refused, "; "))
	}
	if ty != nil {
		if err := ty.verifyStaged(src, out, target); err != nil {
			return nil, guards, fmt.Errorf("named-int: %v", err)
		}
	}
	return out, guards, nil
}

// ObligationKey is the dependency key of one proof: everything the verdict can
// depend on and nothing else. Editing another function's body leaves it
// unchanged; editing any contract, type, the target body, the build target or
// the toolchain changes it.
func ObligationKey(tc *Toolchain, cfg ProverConfig, t Target, src *Source, id string, staged map[string][]byte) string {
	h := sha256.New()
	tags := append([]string(nil), t.Tags...)
	sort.Strings(tags)
	fmt.Fprintf(h, "%s\x00%s\x00%s\x00%s/%s\x00tags=%s\x00cgo=%s\x00pkg=%s\x00id=%s\x00",
		cacheSchema, tc.ID, cfg.semantics(), t.GOOS, t.GOARCH, strings.Join(tags, ","), src.CgoEnabled, src.Name, id)
	names := make([]string, 0, len(staged))
	for n := range staged {
		names = append(names, n)
	}
	sort.Strings(names)
	for _, n := range names {
		fmt.Fprintf(h, "%s\x00%d\x00", n, len(staged[n]))
		h.Write(staged[n])
	}
	return hex.EncodeToString(h.Sum(nil))
}

type cacheEntry struct {
	Schema   string    `json:"schema"`
	Key      string    `json:"key"`
	ID       string    `json:"id"`
	Status   string    `json:"status"`
	Seconds  float64   `json:"seconds"`
	ProvedAt time.Time `json:"proved_at"`
}

// Only proofs are cached. A failure or timeout is re-attempted next run, so a
// transient solver timeout can never stick as a verdict either way.
func cacheGet(dir, key string) bool {
	if dir == "" {
		return false
	}
	data, err := os.ReadFile(filepath.Join(dir, key+".json"))
	if err != nil {
		return false
	}
	var e cacheEntry
	return json.Unmarshal(data, &e) == nil && e.Schema == cacheSchema && e.Key == key && e.Status == "proved"
}

func cachePut(dir string, e cacheEntry) error {
	if dir == "" {
		return nil
	}
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return err
	}
	data, _ := json.Marshal(e)
	tmp, err := os.CreateTemp(dir, ".entry-*")
	if err != nil {
		return err
	}
	if _, err := tmp.Write(data); err != nil {
		tmp.Close()
		return err
	}
	if err := tmp.Close(); err != nil {
		return err
	}
	return os.Rename(tmp.Name(), filepath.Join(dir, e.Key+".json"))
}

// Result is the verdict for one obligation. "not-proved" means the prover did
// not establish the contract; it is evidence to investigate, never by itself
// a bug report.
type Result struct {
	ID       string   `json:"id"`
	Func     string   `json:"func"`
	Status   string   `json:"status"` // proved | not-proved | timeout | deferred | error
	Reason   string   `json:"reason,omitempty"`
	Cache    string   `json:"cache"` // hit | miss | off
	Key      string   `json:"key"`
	Seconds  float64  `json:"seconds"`
	Messages []string `json:"messages,omitempty"`
	// NamedIntGuards counts defined-integer operations rewritten so Gobra
	// overflow-checks them.
	NamedIntGuards int `json:"named_int_guards"`
}

type job struct {
	res    *Result
	staged map[string][]byte
}

var (
	errorAtRE = regexp.MustCompile(`Error at: <(.+?):(\d+):(\d+)> (.*)$`)
	foundRE   = regexp.MustCompile(`Gobra found (\d+) errors?(?: in package (\S+) - \S+)?\.`)
	logLineRE = regexp.MustCompile(`^\d\d:\d\d:\d\d\.\d+ \[`)
)

func loadPerCPU() (float64, error) {
	var raw string
	if runtime.GOOS == "darwin" {
		out, err := exec.Command("sysctl", "-n", "vm.loadavg").Output()
		if err != nil {
			return 0, err
		}
		raw = strings.Trim(strings.TrimSpace(string(out)), "{} ")
	} else {
		out, err := os.ReadFile("/proc/loadavg")
		if err != nil {
			return 0, err
		}
		raw = string(out)
	}
	f := strings.Fields(raw)
	if len(f) == 0 {
		return 0, errors.New("empty load average")
	}
	l, err := strconv.ParseFloat(f[0], 64)
	return l / float64(runtime.NumCPU()), err
}

// runShard proves several staged obligations in ONE JVM (Gobra's recursive
// package mode): each obligation is its own package directory, so a second
// package costs seconds instead of a cold JVM start.
func runShard(ctx context.Context, tc *Toolchain, cfg ProverConfig, root string, jobs []job) {
	start := time.Now()
	finish := func(status, reason string) {
		for _, j := range jobs {
			if j.res.Status == "" {
				j.res.Status, j.res.Reason = status, reason
			}
			j.res.Seconds = time.Since(start).Seconds()
		}
	}
	if cfg.MaxLoadPerCPU > 0 {
		l, err := loadPerCPU()
		if err != nil {
			finish("error", "load probe: "+err.Error())
			return
		}
		if l > cfg.MaxLoadPerCPU {
			finish("deferred", fmt.Sprintf("backpressure: load %.2f/cpu > %.2f", l, cfg.MaxLoadPerCPU))
			return
		}
	}
	byDir := map[string]*job{}
	for i := range jobs {
		dir := filepath.Join(root, "pkgs", jobs[i].res.ID)
		if err := os.MkdirAll(dir, 0o755); err != nil {
			finish("error", err.Error())
			return
		}
		for n, data := range jobs[i].staged {
			if err := os.WriteFile(filepath.Join(dir, n), data, 0o644); err != nil {
				finish("error", err.Error())
				return
			}
		}
		byDir[jobs[i].res.ID] = &jobs[i]
	}
	gdir := filepath.Join(root, "gobra")
	if err := os.MkdirAll(gdir, 0o755); err != nil {
		finish("error", err.Error())
		return
	}
	args := []string{"-n", strconv.Itoa(cfg.Nice), tc.Java, "-Xss128m", fmt.Sprintf("-Xmx%dm", cfg.HeapMB),
		"-jar", tc.Gobra, "-r", "--projectRoot", filepath.Join(root, "pkgs"), "--z3Exe", tc.Z3, "-g", gdir,
		"--packageTimeout", fmt.Sprintf("%ds", int(cfg.PackageTimeout.Seconds()))}
	if cfg.Overflow {
		args = append(args, "--overflow")
	}
	cctx, cancel := context.WithTimeout(ctx, cfg.Deadline)
	defer cancel()
	cmd := exec.Command("nice", args...)
	cmd.Dir = root
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	if err := cmd.Start(); err != nil {
		finish("error", err.Error())
		return
	}
	done := make(chan error, 1)
	go func() { done <- cmd.Wait() }()
	// SIGINT/SIGTERM to goproof (CI cancel, operator stop) must not orphan
	// the prover: the whole process group is killed first.
	sigs := make(chan os.Signal, 1)
	signal.Notify(sigs, syscall.SIGINT, syscall.SIGTERM, syscall.SIGHUP)
	defer signal.Stop(sigs)
	var waitErr error
	timedOut := false
	select {
	case waitErr = <-done:
	case <-cctx.Done():
		timedOut = true
		_ = syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
		waitErr = <-done
	case sig := <-sigs:
		_ = syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
		<-done
		fmt.Fprintf(os.Stderr, "goproof: %v: prover process group killed\n", sig)
		os.Exit(130)
	}
	_ = os.WriteFile(filepath.Join(root, "gobra.log"), out.Bytes(), 0o644)

	pkgsRoot := filepath.Join(root, "pkgs") + string(os.PathSeparator)
	completed := map[string]int{}
	var last *job
	sc := bufio.NewScanner(bytes.NewReader(out.Bytes()))
	sc.Buffer(make([]byte, 1<<20), 1<<24)
	for sc.Scan() {
		line := sc.Text()
		if m := errorAtRE.FindStringSubmatch(line); m != nil {
			rel := strings.TrimPrefix(m[1], pkgsRoot)
			id := strings.SplitN(rel, string(os.PathSeparator), 2)[0]
			if j, ok := byDir[id]; ok {
				file := strings.TrimPrefix(rel, id+string(os.PathSeparator))
				j.res.Messages = append(j.res.Messages, fmt.Sprintf("%s:%s:%s: %s", file, m[2], m[3], strings.TrimSpace(m[4])))
				last = j
			} else {
				last = nil
			}
			continue
		}
		if m := foundRE.FindStringSubmatch(line); m != nil {
			n, _ := strconv.Atoi(m[1])
			if m[2] != "" {
				completed[m[2]] = n
			} else if len(jobs) == 1 {
				completed[jobs[0].res.ID] = n
			}
			last = nil
			continue
		}
		if last != nil && !logLineRE.MatchString(line) && strings.TrimSpace(line) != "" && len(last.res.Messages) > 0 {
			last.res.Messages[len(last.res.Messages)-1] += " | " + strings.TrimSpace(line)
		}
	}
	evidence := statsEvidence(gdir)
	for id, j := range byDir {
		n, ok := completed[id]
		switch {
		case len(j.res.Messages) > 0 || (ok && n > 0):
			j.res.Status, j.res.Reason = "not-proved", classify(j.res.Messages)
		case ok && n == 0 && evidence[id+"\x00"+lastComponent(j.res.Func)]:
			j.res.Status = "proved"
		case ok && n == 0:
			j.res.Status, j.res.Reason = "error", "Gobra reported 0 errors but its stats carry no verified body for the target"
		case timedOut:
			j.res.Status, j.res.Reason = "timeout", fmt.Sprintf("deadline %s exceeded", cfg.Deadline)
		case strings.Contains(strings.ToLower(out.String()), "timeout") || strings.Contains(out.String(), "timed out"):
			j.res.Status, j.res.Reason = "timeout", fmt.Sprintf("package timeout %s", cfg.PackageTimeout)
		default:
			j.res.Status, j.res.Reason = "error", fmt.Sprintf("no verdict from Gobra (exit: %v)", waitErr)
		}
	}
	finish("error", "unreached")
}

func lastComponent(key string) string {
	if i := strings.LastIndex(key, "."); i >= 0 {
		return key[i+1:]
	}
	return key
}

func classify(msgs []string) string {
	for _, m := range msgs {
		if strings.Contains(m, "might ") || strings.Contains(m, "may cause") {
			return "verification: contract not established (investigate; not by itself a bug)"
		}
	}
	return "frontend: staging, parse or type error (proof not attempted)"
}

// statsEvidence returns "<pkgdir>\x00<func>" for every function Gobra really
// verified with a body. A run that skips the target can then never pass.
func statsEvidence(gdir string) map[string]bool {
	ev := map[string]bool{}
	data, err := os.ReadFile(filepath.Join(gdir, "stats.json"))
	if err != nil {
		return ev
	}
	var entries []struct {
		PkgID   string `json:"pkgId"`
		Name    string `json:"name"`
		Members []struct {
			Success  bool `json:"success"`
			Verified bool `json:"verified"`
			HasBody  bool `json:"hasBody"`
		} `json:"viperMembers"`
	}
	if json.Unmarshal(data, &entries) != nil {
		return ev
	}
	for _, e := range entries {
		pkgDir := strings.SplitN(e.PkgID, " - ", 2)[0]
		ok := len(e.Members) > 0
		for _, m := range e.Members {
			ok = ok && m.Success && m.Verified && m.HasBody
		}
		if ok {
			ev[filepath.Base(pkgDir)+"\x00"+lastComponent(e.Name)] = true
		}
	}
	return ev
}

// ProveAll runs every cache miss, sharded over at most cfg.Jobs JVMs.
func ProveAll(ctx context.Context, tc *Toolchain, cfg ProverConfig, workdir, cacheDir string, misses []job) error {
	if len(misses) == 0 {
		return nil
	}
	n := max(1, min(cfg.Jobs, len(misses)))
	shards := make([][]job, n)
	for i, j := range misses {
		shards[i%n] = append(shards[i%n], j)
	}
	var wg sync.WaitGroup
	for i, s := range shards {
		root := filepath.Join(workdir, fmt.Sprintf("shard%d", i))
		if err := os.RemoveAll(root); err != nil {
			return err
		}
		wg.Add(1)
		go func(root string, s []job) {
			defer wg.Done()
			runShard(ctx, tc, cfg, root, s)
		}(root, s)
	}
	wg.Wait()
	for _, j := range misses {
		if j.res.Status == "proved" {
			if err := cachePut(cacheDir, cacheEntry{Schema: cacheSchema, Key: j.res.Key, ID: j.res.ID, Status: "proved", Seconds: j.res.Seconds, ProvedAt: time.Now().UTC()}); err != nil {
				return err
			}
		}
	}
	return nil
}
