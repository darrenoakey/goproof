// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Silicon src/main/scala/decider/ProverStdIO.scala

package silicon

import (
	"bufio"
	"fmt"
	"io"
	"os"
	"os/exec"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"time"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

type ProverStdIO interface {
	Prover
	Is_ProverStdIO()
	Start()
	Stop()
	OnUnsat()
	Comment(str func() string)
	AssumeInternal(term string, label rt.Option[string])
	AssertInternal(goal string, timeout rt.Option[int], label rt.Option[string]) bool
	ExeEnvironmentalVariable() string
	Dependencies() []*silver.DefaultDependency
	StartUpArgs() []string
	SetTimeout(timeout rt.Option[int])
	GetProverPath() *rt.Path
	SetPushPopScopeDepth(v int)
	LastTimeout() int
	SetLastTimeout(v int)
	ProverPath() *rt.Path
	SetProverPath(p *rt.Path)
	AllDecls() []Decl
	AllEmits() []string
	CreateProverInstance(userArgsString rt.Option[string]) *exec.Cmd
	NextProverLabel() string
	AssertUsingPushPop(goal string, timeout rt.Option[int], label rt.Option[string]) (bool, int64)
	RetrieveAndSaveModel()
	RetrieveReasonUnknown()
	AssertUsingSoftConstraints(goal string, timeout rt.Option[int]) (bool, int64)
	ReadSuccess()
	ReadUnsat() bool
	ReadModel(separator string) string
	ReadLine() string
	LogToFile(str string)
	WriteLine(out string)
	LogfileWriter() *silver.JPrintWriter
	SetLogfileWriter(v *silver.JPrintWriter)
	Prover() *exec.Cmd
	SetProver(v *exec.Cmd)
	ProverShutdownHook() *rt.ShutdownHook
	SetProverShutdownHook(v *rt.ShutdownHook)
	Input() *proverStdIOBufferedReader
	SetInput(v *proverStdIOBufferedReader)
	Output() io.Writer
	SetOutput(v io.Writer)
	ProverLabelId() int
	SetProverLabelId(v int)
	LastReasonUnknown() *string
	SetLastReasonUnknown(v *string)
	LastModel() *string
	SetLastModel(v *string)
}

// ProverStdIOBase holds the state and the concrete members of the abstract class ProverStdIO.
type ProverStdIOBase struct {
    sourceStdIO *sourceZ3ProverOwner
	ProverLikeBase
	uniqueId           string
	termConverter      *TermToSMTLib2Converter
	identifierFactory  IdentifierFactory
	reporter           silver.Reporter
	logger             *logging.Logger
	pushPopScopeDepth  int
	lastTimeout        int
	logfileWriter      *silver.JPrintWriter
	prover             *exec.Cmd
	proverShutdownHook *rt.ShutdownHook
	input              *proverStdIOBufferedReader
	output             io.Writer
	allDecls           []Decl
	allEmits           []string
	proverLabelId      int
	proverPath         *rt.Path
	lastReasonUnknown  *string
	lastModel          *string
	// procIn and procOut are the pipe ends that connect this process to the prover process.
	procIn  io.WriteCloser
	procOut io.ReadCloser
	// lock is the monitor of the synchronized block in stop().
	lock sync.Mutex
}

// InitProverStdIO is the constructor of the abstract class ProverStdIO.
func (b *ProverStdIOBase) InitProverStdIO(uniqueId string, termConverter *TermToSMTLib2Converter, identifierFactory IdentifierFactory, reporter silver.Reporter) { b.requireOrdinaryStdIO();
	b.ProverLikeInit()
	b.uniqueId = uniqueId
	b.termConverter = termConverter
	b.identifierFactory = identifierFactory
	b.reporter = reporter
	b.logger = logging.GetLogger(rt.JavaClassName("viper.silicon.decider", b.Self()))
	b.pushPopScopeDepth = 0
	b.lastTimeout = -1
	b.allDecls = []Decl{}
	b.allEmits = []string{}
	b.proverLabelId = 0
}

func (*ProverStdIOBase) Is_Prover() {}

func (*ProverStdIOBase) Is_ProverStdIO() {}

func (b *ProverStdIOBase) UniqueId() string { b.requireOrdinaryStdIO(); return b.uniqueId }

func (b *ProverStdIOBase) TermConverter() *TermToSMTLib2Converter { b.requireOrdinaryStdIO(); return b.termConverter }

func (b *ProverStdIOBase) Reporter() silver.Reporter { b.requireOrdinaryStdIO(); return b.reporter }

func (b *ProverStdIOBase) PushPopScopeDepth() int { b.requireOrdinaryStdIO(); return b.pushPopScopeDepth }

func (b *ProverStdIOBase) SetPushPopScopeDepth(v int) { b.requireOrdinaryStdIO(); b.pushPopScopeDepth = v }

func (b *ProverStdIOBase) LastTimeout() int { b.requireOrdinaryStdIO(); return b.lastTimeout }

func (b *ProverStdIOBase) SetLastTimeout(v int) { b.requireOrdinaryStdIO(); b.lastTimeout = v }

func (b *ProverStdIOBase) ProverPath() *rt.Path { b.requireOrdinaryStdIO(); return b.proverPath }

func (b *ProverStdIOBase) SetProverPath(p *rt.Path) { b.requireOrdinaryStdIO(); b.proverPath = p }

func (b *ProverStdIOBase) AllDecls() []Decl { b.requireOrdinaryStdIO(); return b.allDecls }

func (b *ProverStdIOBase) AllEmits() []string { b.requireOrdinaryStdIO(); return b.allEmits }

func (b *ProverStdIOBase) readLineFromInput() string { b.requireOrdinaryStdIO();
	line, ok := proverStdIOReadLine(b.input)
	if !ok {
		panic(NewProverInteractionFailed(b.uniqueId, "Interaction with prover yielded null. This might indicate that the prover crashed."))
	}
	return line
}

func (b *ProverStdIOBase) Version() *Version { if b.sourceStdIO!=nil{v,k:=sourceZ3BoundVersion(b.sourceStdIOSelectedSelf());if !k{b.sourceStdIOUnavailable()};return v};b.requireOrdinaryStdIO();
	versionPattern := regexp.MustCompile(`^\(?\s*:version\s+"(.*?)(?:\s*-.*?)?"\)?$`)
	line := ""

	b.WriteLine("(get-info :version)")

	line = b.readLineFromInput()
	b.Comment(func() string { return line })

	if m := versionPattern.FindStringSubmatch(line); m != nil {
		return NewVersion(m[1])
	}
	panic(NewProverInteractionFailed(b.uniqueId, "Unexpected output of prover while getting version: "+line))
}

func (b *ProverStdIOBase) Start() { if b.sourceStdIO!=nil{if !sourceZ3StartBound(b.sourceStdIOSelectedSelf()){b.sourceStdIOUnavailable()};return};b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	self.Start2(VerifierObj.Config().ProverArgs())
}

func (b *ProverStdIOBase) Start2(userArgsString rt.Option[string]) { b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	// Calling `start()` multiple times in a row would leak memory and prover processes.
	if b.proverShutdownHook != nil {
		panic(rt.NewAssertionError("stop() should be called between any pair of start() calls"))
	}
	b.pushPopScopeDepth = 0
	b.lastTimeout = -1
	if !VerifierObj.Config().OutputProverLog() {
		b.logfileWriter = nil
	} else {
		b.logfileWriter = silver.Common.PrintWriter(VerifierObj.Config().ProverLogFile(b.uniqueId), true, false)
	}
	b.proverPath = self.GetProverPath()
	cmd := b.CreateProverInstance(userArgsString)
	b.prover = cmd
	b.input = &proverStdIOBufferedReader{r: bufio.NewReader(b.procOut)}
	b.output = b.procIn
	// Register a shutdown hook to stop prover when the JVM gracefully terminates.
	// Note that if the JVM abruptly terminates (e.g. because of a SIGKILL)
	// this hook will not be executed and the prover process will be left running.
	b.proverShutdownHook = rt.NewShutdownHook(func() {
		if cmd.ProcessState == nil && cmd.Process != nil {
			_ = cmd.Process.Kill()
		}
	})
	rt.AddShutdownHook(b.proverShutdownHook)
}

func (b *ProverStdIOBase) CreateProverInstance(userArgsString rt.Option[string]) *exec.Cmd { b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	// One can pass some options. This allows to check whether they have been received.
	msg := fmt.Sprintf("Starting prover at location '%s'", b.proverPath.String())
	b.reporter.Report(silver.NewConfigurationConfirmation(msg))
	b.logger.Debug(msg)

	proverFile := b.proverPath.String()

	if !proverStdIOIsFile(proverFile) {
		panic(NewExternalToolError("Prover", "Cannot run prover at location '"+proverFile+"': not a file."))
	}

	if !proverStdIOCanExecute(proverFile) {
		panic(NewExternalToolError("Prover", "Cannot run prover at location '"+proverFile+"': file is not executable."))
	}

	var userProvidedArgs []string
	if userArgsString.IsEmpty() {
		userProvidedArgs = []string{}
	} else {
		args := userArgsString.Get()
		// One can pass some options. This allows to check whether they have been received.
		msg := "Additional command-line arguments are " + args
		b.reporter.Report(silver.NewConfigurationConfirmation(msg))
		b.logger.Debug(msg)
		userProvidedArgs = []string{}
		for _, a := range proverStdIOSplitJava(args, " ") {
			userProvidedArgs = append(userProvidedArgs, proverStdIOTrim(a))
		}
	}

	argv := append([]string{proverFile}, self.StartUpArgs()...)
	argv = append(argv, userProvidedArgs...)
	cmd := exec.Command(argv[0], argv[1:]...)

	// builder.redirectErrorStream(true)
	// The pipes are operating system pipes, i.e. reading yields end of input once the prover process has ended.
	procIn, err := cmd.StdinPipe()
	if err != nil {
		panic(rt.NewIOException(err.Error()))
	}
	fromProver, err := cmd.StdoutPipe()
	if err != nil {
		panic(rt.NewIOException(err.Error()))
	}
	cmd.Stderr = cmd.Stdout
	b.procIn = procIn
	b.procOut = fromProver

	if err := cmd.Start(); err != nil {
		panic(rt.NewIOException(err.Error()))
	}
	return cmd
}

func (b *ProverStdIOBase) Reset() { if b.sourceStdIO!=nil{if !sourceZ3StopBound(b.sourceStdIOSelectedSelf())||!sourceZ3StartBound(b.sourceStdIOSelectedSelf()){b.sourceStdIOUnavailable()};return};b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	self.Stop()
	self.Start()
}

/* The statement input.close() does not always terminate (e.g. if there is data left to be read).
 * It therefore makes sense to first kill the prover process because then the channel is closed from
 * the other side first, resulting in the close() method to terminate.
 */
func (b *ProverStdIOBase) Stop() { if b.sourceStdIO!=nil{if !sourceZ3StopBound(b.sourceStdIOSelectedSelf()){b.sourceStdIOUnavailable()};return};b.requireOrdinaryStdIO();
	b.lock.Lock()
	defer b.lock.Unlock()
	if b.logfileWriter != nil {
		b.logfileWriter.Flush()
	}
	if b.prover != nil {
		_ = b.prover.Process.Kill()
		proverStdIOWaitFor(b.prover, 10*time.Second) /* Makes the current thread wait until the process has been shut down */
	}

	if b.logfileWriter != nil {
		b.logfileWriter.Close()
	}
	if b.input != nil && b.procOut != nil {
		_ = b.procOut.Close()
	}
	if b.output != nil && b.procIn != nil {
		_ = b.procIn.Close()
	}

	if b.proverShutdownHook != nil {
		// Deregister the shutdown hook, otherwise the prover process that has been stopped cannot be garbage collected.
		// Explanation: https://blog.creekorful.org/2020/03/classloader-and-memory-leaks/
		// Bug report: https://github.com/viperproject/silicon/issues/579
		rt.RemoveShutdownHook(b.proverShutdownHook)
		b.proverShutdownHook = nil
	}
	b.allDecls = []Decl{}
	b.allEmits = []string{}
	b.SetPreambleAssumptions([]*DebugAxiom{})
}

func (b *ProverStdIOBase) Push(n int, timeout rt.Option[int]) { b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	self.SetTimeout(timeout)
	b.pushPopScopeDepth += n
	var cmd string
	if n == 1 {
		cmd = "(push)"
	} else {
		cmd = "(push " + strconv.Itoa(n) + ")"
	}
	cmd = cmd + " ; " + strconv.Itoa(b.pushPopScopeDepth)
	b.WriteLine(cmd)
	b.ReadSuccess()
}

func (b *ProverStdIOBase) Pop(n int) { b.requireOrdinaryStdIO();
	var cmd string
	if n == 1 {
		cmd = "(pop)"
	} else {
		cmd = "(pop " + strconv.Itoa(n) + ")"
	}
	cmd = cmd + " ; " + strconv.Itoa(b.pushPopScopeDepth)
	b.pushPopScopeDepth -= n
	b.WriteLine(cmd)
	b.ReadSuccess()
}

func (b *ProverStdIOBase) Emit(content string) { if b.sourceStdIO!=nil{w,k:=sourceZ3BoundOperations(b.sourceStdIOSelectedSelf());if !k||!sourceZ3ProverEmit(b.sourceStdIOSelectedSelf(),content,w){b.sourceStdIOUnavailable()};return};b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	if self.DebugMode() {
		b.allEmits = rt.Append(b.allEmits, content)
	}
	b.WriteLine(content)
	b.ReadSuccess()
}

func (b *ProverStdIOBase) GetAllEmits() []string { b.requireOrdinaryStdIO(); return b.allEmits }

func (b *ProverStdIOBase) SetOption(name string, value string) string { if b.sourceStdIO!=nil{x:=b.sourceStdIOSelectedSelf();w,k:=sourceZ3BoundOperations(x);if !k{b.sourceStdIOUnavailable()};old,_,k:=sourceZ3ProverSetOption(x,name,value,w);if !k{b.sourceStdIOUnavailable()};return old};b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	b.WriteLine("(get-option :" + name + ")")
	oldVal := b.ReadLine()
	if oldVal == "unsupported" {
		panic(NewProverInteractionFailed(b.uniqueId, "Prover does not support option "+name))
	}
	self.Emit("(set-option :" + name + " " + value + ")")
	return oldVal
}

//  private val quantificationLogger = bookkeeper.logfiles("quantification-problems")

func (b *ProverStdIOBase) Assume(term Term) { if b.sourceStdIO!=nil{w,k:=sourceZ3BoundOperations(b.sourceStdIOSelectedSelf());if !k||!sourceZ3ProverAssume(b.sourceStdIOSelectedSelf(),term,w){b.sourceStdIOUnavailable()};return};b.requireOrdinaryStdIO();
	//    /* Detect certain simple problems with quantifiers.
	//     * Note that the current checks don't take in account whether or not a
	//     * quantification occurs in positive or negative position.
	//     */
	//    term.deepCollect{case q: Quantification => q}.foreach(q => {
	//      val problems = QuantifierSupporter.detectQuantificationProblems(q)
	//
	//      if (problems.nonEmpty) {
	//        quantificationLogger.println(s"\n\n${q.toString(true)}")
	//        quantificationLogger.println("Problems:")
	//        problems.foreach(p => quantificationLogger.println(s"  $p"))
	//      }
	//    })
	self := b.Self().(ProverStdIO)
	self.AssumeInternal(b.termConverter.Convert(term), rt.None[string]())
}

func (b *ProverStdIOBase) NextProverLabel() string { b.requireOrdinaryStdIO();
	label := "prover_" + strconv.Itoa(b.proverLabelId)
	b.proverLabelId += 1
	return label
}

func (b *ProverStdIOBase) AssumeInternal(term string, label rt.Option[string]) { b.requireOrdinaryStdIO();
	//    bookkeeper.assumptionCounter += 1

	b.writeAssert(term, proverStdIOLabelOr(b, label, VerifierObj.Config().EnableUnsatCores().Apply()))
}

func (b *ProverStdIOBase) writeAssert(term string, name rt.Option[string]) { b.requireOrdinaryStdIO();
	if name.IsDefined() {
		b.WriteLine("(assert (! " + term + " :named " + name.Get() + "))")
	} else {
		b.WriteLine("(assert " + term + ")")
	}

	b.ReadSuccess()
}

func (b *ProverStdIOBase) Assert(goal Term, timeout rt.Option[int]) bool { b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	return self.AssertInternal(b.termConverter.Convert(goal), timeout, rt.None[string]())
}

func (b *ProverStdIOBase) AssertInternal(goal string, timeout rt.Option[int], label rt.Option[string]) bool { b.requireOrdinaryStdIO();
	//    bookkeeper.assertionCounter += 1

	var result bool
	var duration int64
	mode := VerifierObj.Config().AssertionMode().Apply()
	switch mode {
	case SoftConstraints:
		result, duration = b.AssertUsingSoftConstraints(goal, timeout)
	case PushPop:
		result, duration = b.AssertUsingPushPop(goal, timeout, label)
	default:
		panic(rt.NewMatchError(mode))
	}

	b.Comment(func() string { return silver.FormatPkg.FormatMillisReadably(duration) })
	b.Comment(func() string { return "(get-info :all-statistics)" })

	return result
}

func (b *ProverStdIOBase) AssertUsingPushPop(goal string, timeout rt.Option[int], label rt.Option[string]) (bool, int64) { b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	self.Push(1, rt.None[int]())
	self.SetTimeout(timeout)

	b.writeAssert("(not "+goal+")", proverStdIOLabelOr(b, label, VerifierObj.Config().EnableUnsatCores().Apply()))

	startTime := time.Now().UnixMilli()
	b.WriteLine("(check-sat)")
	result := b.ReadUnsat()
	endTime := time.Now().UnixMilli()

	if !result {
		b.RetrieveAndSaveModel()
		b.RetrieveReasonUnknown()
	} else {
		b.Self().(ProverStdIO).OnUnsat()
	}

	self.Pop(1)

	return result, endTime - startTime
}

/**
 * Invoked right after the prover reported unsat for an assertion checked via push/pop or for a check.
 */
func (b *ProverStdIOBase) OnUnsat() { b.requireOrdinaryStdIO();
	if VerifierObj.Config().EnableUnsatCores().Apply() {
		b.WriteLine("(get-unsat-core)")
		b.ReadLine()
	}
}

func (b *ProverStdIOBase) Saturate2(data rt.Option[*ProverStateSaturationTimeout]) { b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	if data.IsDefined() {
		d := data.Get()
		self.Saturate(d.Timeout(), d.Comment())
	}
	/* None: Don't do anything */
}

func (b *ProverStdIOBase) Saturate(timeout int, comment string) { b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	b.Comment(func() string { return "State saturation: " + comment })
	self.SetTimeout(rt.Some(timeout))
	b.WriteLine("(check-sat)")
	b.ReadLine()
}

func (b *ProverStdIOBase) RetrieveAndSaveModel() { b.requireOrdinaryStdIO();
	if VerifierObj.Config().Counterexample().ToOption().IsDefined() {
		b.WriteLine("(get-model)")

		model := proverStdIOTrim(b.ReadModel("\n"))
		if strings.HasPrefix(model, "\"") {
			model = strings.ReplaceAll(model, "\"", "")
		}
		b.lastModel = &model
	}
}

func (b *ProverStdIOBase) RetrieveReasonUnknown() { b.requireOrdinaryStdIO();
	if VerifierObj.Config().ReportReasonUnknown().Apply() {
		b.WriteLine("(get-info :reason-unknown)")
		result := b.ReadLine()
		if strings.HasPrefix(result, "(:reason-unknown \"") {
			result = result[18 : len(result)-2]
		}
		b.lastReasonUnknown = &result
	}
}

func (b *ProverStdIOBase) HasModel() bool { b.requireOrdinaryStdIO();
	return b.lastModel != nil
}

func (b *ProverStdIOBase) IsModelValid() bool { b.requireOrdinaryStdIO();
	return b.lastModel != nil && !strings.Contains(*b.lastModel, "model is not available")
}

func (b *ProverStdIOBase) AssertUsingSoftConstraints(goal string, timeout rt.Option[int]) (bool, int64) { b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	self.SetTimeout(timeout)

	guard := self.Fresh("grd", []Sort{}, Bool)
	guardApp := AppObj.Apply2(guard, []Term{})

	b.WriteLine("(assert (=> " + rt.Str(guardApp) + " (not " + goal + ")))")
	b.ReadSuccess()

	startTime := time.Now().UnixMilli()
	b.WriteLine("(check-sat " + rt.Str(guardApp) + ")")
	result := b.ReadUnsat()
	endTime := time.Now().UnixMilli()

	if !result {
		b.RetrieveAndSaveModel()
	}

	return result, endTime - startTime
}

func (b *ProverStdIOBase) Check(timeout rt.Option[int]) Result { b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	self.SetTimeout(timeout)

	b.WriteLine("(check-sat)")

	var result Result
	answer := b.ReadLine()
	switch answer {
	case "sat":
		result = Sat
	case "unsat":
		result = Unsat
	case "unknown":
		result = Unknown
	default:
		panic(rt.NewMatchError(answer))
	}

	if result == Unsat {
		b.Self().(ProverStdIO).OnUnsat()
	}

	return result
}

func (b *ProverStdIOBase) Statistics() rt.Map[string, string] { b.requireOrdinaryStdIO();
	repeat := true
	line := ""
	stats := map[string]string{}
	entryPattern := regexp.MustCompile(`^\(?\s*:([A-za-z\-]+)\s+((?:\d+\.)?\d+)\)?$`)

	b.WriteLine("(get-info :all-statistics)")

	for {
		line = b.readLineFromInput()
		b.Comment(func() string { return line })

		/* Check that the first line starts with "(:". */
		if line == "" && !strings.HasPrefix(line, "(:") {
			panic(NewProverInteractionFailed(b.uniqueId, "Unexpected output of prover while reading statistics: "+line))
		}

		if m := entryPattern.FindStringSubmatch(line); m != nil {
			stats[m[1]] = m[2]
		}

		repeat = !strings.HasSuffix(line, ")")
		if !repeat {
			break
		}
	}

	// SortedMap ordering is preserved by the conversion to an immutable map.
	keys := make([]string, 0, len(stats))
	for k := range stats {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	es := []rt.Tuple2[string, string]{}
	for _, k := range keys {
		es = append(es, rt.T2(k, stats[k]))
	}
	return rt.MapOf(es...)
}

func (b *ProverStdIOBase) Comment(str func() string) { if b.sourceStdIO!=nil{if _,k:=sourceZ3BoundOperations(b.sourceStdIOSelectedSelf());!k{b.sourceStdIOUnavailable()};return};b.requireOrdinaryStdIO();
	if b.logfileWriter != nil {
		sanitisedStr := strings.ReplaceAll(strings.ReplaceAll(str(), "\r", ""), "\n", "\n; ")

		b.LogToFile("; " + sanitisedStr)
	}
}

func (b *ProverStdIOBase) Fresh(name string, argSorts []Sort, resultSort Sort) Function { b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	id := b.identifierFactory.Fresh(name)
	fun := FunObj.Apply2(id, argSorts, resultSort)
	decl := FunctionDeclObj.Apply(fun)

	self.Emit(b.termConverter.Convert3(decl))

	return fun
}

func (b *ProverStdIOBase) Declare(decl Decl) { if b.sourceStdIO!=nil{w,k:=sourceZ3BoundOperations(b.sourceStdIOSelectedSelf());if !k||!sourceZ3ProverDeclare(b.sourceStdIOSelectedSelf(),decl,w){b.sourceStdIOUnavailable()};return};b.requireOrdinaryStdIO();
	self := b.Self().(ProverStdIO)
	str := b.termConverter.Convert3(decl)
	if self.DebugMode() {
		b.allDecls = rt.Append(b.allDecls, decl)
	}
	self.Emit(str)
}

//  def resetAssertionCounter() { bookkeeper.assertionCounter = 0 }
//  def resetAssumptionCounter() { bookkeeper.assumptionCounter = 0 }

//  def resetCounters() {
//    resetAssertionCounter()
//    resetAssumptionCounter()
//  }

/* TODO: Handle multi-line output, e.g. multiple error messages. */

func (b *ProverStdIOBase) ReadSuccess() { b.requireOrdinaryStdIO();
	answer := b.ReadLine()

	if answer != "success" {
		panic(NewProverInteractionFailed(b.uniqueId, "Unexpected output of prover. Expected 'success' but found: "+answer))
	}
}

func (b *ProverStdIOBase) ReadUnsat() bool { b.requireOrdinaryStdIO();
	result := b.ReadLine()
	switch result {
	case "unsat":
		return true
	case "sat":
		return false
	case "unknown":
		return false
	default:
		panic(NewProverInteractionFailed(b.uniqueId, "Unexpected output of prover while trying to refute an assertion: "+result))
	}
}

func (b *ProverStdIOBase) ReadModel(separator string) string { b.requireOrdinaryStdIO();
	return rt.TryCatch(func() string {
		endFound := false
		var result strings.Builder
		firstTime := true
		for !endFound {
			nextLine := b.readLineFromInput()
			if strings.HasSuffix(proverStdIOTrim(nextLine), "\"") || (firstTime && !strings.HasPrefix(nextLine, "\"")) {
				endFound = true
			}
			result.WriteString(separator)
			result.WriteString(nextLine)
			firstTime = false
		}
		return result.String()
	}, func(e error) (string, bool) {
		fmt.Println("Error reading model: " + rt.Str(e))
		return "", true
	}, nil)
}

func (b *ProverStdIOBase) ReadLine() string { b.requireOrdinaryStdIO();
	repeat := true
	result := ""

	for repeat {
		result = b.readLineFromInput()
		if strings.ToLower(result) != "success" {
			b.Comment(func() string { return result })
		}

		warning := strings.HasPrefix(result, "WARNING")
		if warning {
			msg := "Prover warning: " + result
			b.reporter.Report(silver.NewInternalWarningMessage(msg))
			b.logger.Warn(msg)
		}

		// When `smt.qi.profile` is `true`, Z3 periodically reports the quantifier instantiations using the format
		// `[quantifier_instances] "<quantifier_id>" : <instances> : <maximum generation> : <maximum cost>`.
		// See: https://github.com/Z3Prover/z3/issues/4522
		qiProfile := strings.HasPrefix(result, "[quantifier_instances]")
		if qiProfile {
			qiInfo := []string{}
			for _, p := range proverStdIOSplitJava(strings.TrimPrefix(result, "[quantifier_instances]"), ":") {
				qiInfo = append(qiInfo, proverStdIOTrim(p))
			}
			if len(qiInfo) != 4 {
				msg := "Invalid quantifier instances line from prover: " + result
				b.reporter.Report(silver.NewInternalWarningMessage(msg))
				b.logger.Warn(msg)
			} else {
				b.reporter.Report(silver.NewQuantifierInstantiationsMessage(qiInfo[0], proverStdIOToInt(qiInfo[1]), proverStdIOToInt(qiInfo[2]), proverStdIOToInt(qiInfo[3])))
				b.logger.Info(result)
			}
		}

		repeat = warning || qiProfile
	}

	return result
}

func (b *ProverStdIOBase) LogToFile(str string) { b.requireOrdinaryStdIO();
	if b.logfileWriter != nil {
		b.logfileWriter.Println(str)
	}
}

func (b *ProverStdIOBase) WriteLine(out string) { b.requireOrdinaryStdIO();
	b.LogToFile(out)
	fmt.Fprintln(b.output, out)
}

func (b *ProverStdIOBase) GetModel() *silver.Model { b.requireOrdinaryStdIO();
	if b.lastModel == nil {
		// Model(null): parsing a null input fails with a NullPointerException.
		panic(rt.NewRuntimeException("java.lang.NullPointerException"))
	}
	return silver.ModelObj.Apply(*b.lastModel)
}

func (b *ProverStdIOBase) GetReasonUnknown() *string { b.requireOrdinaryStdIO(); return b.lastReasonUnknown }

func (b *ProverStdIOBase) ClearLastAssert() { b.requireOrdinaryStdIO();
	b.lastReasonUnknown = nil
	b.lastModel = nil
}

func (b *ProverStdIOBase) GetAllDecls() []Decl { b.requireOrdinaryStdIO(); return b.allDecls }

// proverStdIOBufferedReader is java.io.BufferedReader as far as readLine is concerned.
type proverStdIOBufferedReader struct {
	r      *bufio.Reader
	skipLF bool // the last line ended with '\r': a following '\n' belongs to it
}

// proverStdIOReadLine is BufferedReader.readLine: the line without its terminator ('\n', '\r' or "\r\n"), or false at
// the end of the input. After '\r' it returns at once and does not wait for the next character.
func proverStdIOReadLine(r *proverStdIOBufferedReader) (string, bool) {
	if r == nil {
		return "", false
	}
	var line []byte
	for {
		c, err := r.r.ReadByte()
		if err != nil {
			return string(line), len(line) > 0
		}
		skip := r.skipLF && c == '\n'
		r.skipLF = false
		switch {
		case skip:
		case c == '\n':
			return string(line), true
		case c == '\r':
			r.skipLF = true
			return string(line), true
		default:
			line = append(line, c)
		}
	}
}

// proverStdIOTrim mirrors Scala's String.trim, which removes every character <= ' '.
func proverStdIOTrim(s string) string {
	return strings.TrimFunc(s, func(r rune) bool { return r <= ' ' })
}

// proverStdIOSplitJava mirrors Java's String.split(regex) for a literal separator:
// trailing empty strings are removed, and a string without the separator is returned whole.
func proverStdIOSplitJava(s string, sep string) []string {
	return rt.JavaSplit(s, sep)
}

func proverStdIOToInt(s string) int {
	n, err := strconv.Atoi(s)
	if err != nil {
		panic(rt.NewRuntimeException(err.Error()))
	}
	return n
}

// proverStdIOLabelOr mirrors label.orElse(Option.when(enable)(nextProverLabel())):
// nextProverLabel is only evaluated when no label is given and unsat cores are enabled.
func proverStdIOLabelOr(b *ProverStdIOBase, label rt.Option[string], enable bool) rt.Option[string] {
	if label.IsDefined() {
		return label
	}
	if enable {
		return rt.Some(b.NextProverLabel())
	}
	return rt.None[string]()
}

// proverStdIOIsFile mirrors java.io.File.isFile.
func proverStdIOIsFile(path string) bool {
	fi, err := os.Stat(path)
	return err == nil && fi.Mode().IsRegular()
}

// proverStdIOCanExecute mirrors java.io.File.canExecute.
func proverStdIOCanExecute(path string) bool {
	return syscall.Access(path, 0x1) == nil
}

// proverStdIOWaitFor mirrors Process.waitFor(timeout): it waits for the process to end or the timeout to pass.
func proverStdIOWaitFor(cmd *exec.Cmd, d time.Duration) {
	done := make(chan struct{})
	go func() {
		_ = cmd.Wait()
		close(done)
	}()
	select {
	case <-done:
	case <-time.After(d):
	}
}

func (b *ProverStdIOBase) LogfileWriter() *silver.JPrintWriter { b.requireOrdinaryStdIO(); return b.logfileWriter }

func (b *ProverStdIOBase) SetLogfileWriter(v *silver.JPrintWriter) { b.requireOrdinaryStdIO(); b.logfileWriter = v }

func (b *ProverStdIOBase) Prover() *exec.Cmd { b.requireOrdinaryStdIO(); return b.prover }

func (b *ProverStdIOBase) SetProver(v *exec.Cmd) { b.requireOrdinaryStdIO(); b.prover = v }

func (b *ProverStdIOBase) ProverShutdownHook() *rt.ShutdownHook { b.requireOrdinaryStdIO(); return b.proverShutdownHook }

func (b *ProverStdIOBase) SetProverShutdownHook(v *rt.ShutdownHook) { b.requireOrdinaryStdIO(); b.proverShutdownHook = v }

func (b *ProverStdIOBase) Input() *proverStdIOBufferedReader { b.requireOrdinaryStdIO(); return b.input }

func (b *ProverStdIOBase) SetInput(v *proverStdIOBufferedReader) { b.requireOrdinaryStdIO(); b.input = v }

func (b *ProverStdIOBase) Output() io.Writer { b.requireOrdinaryStdIO(); return b.output }

func (b *ProverStdIOBase) SetOutput(v io.Writer) { b.requireOrdinaryStdIO(); b.output = v }

func (b *ProverStdIOBase) ProverLabelId() int { b.requireOrdinaryStdIO(); return b.proverLabelId }

func (b *ProverStdIOBase) SetProverLabelId(v int) { b.requireOrdinaryStdIO(); b.proverLabelId = v }

func (b *ProverStdIOBase) LastReasonUnknown() *string { b.requireOrdinaryStdIO(); return b.lastReasonUnknown }

func (b *ProverStdIOBase) SetLastReasonUnknown(v *string) { b.requireOrdinaryStdIO(); b.lastReasonUnknown = v }

func (b *ProverStdIOBase) LastModel() *string { b.requireOrdinaryStdIO(); return b.lastModel }

func (b *ProverStdIOBase) SetLastModel(v *string) { b.requireOrdinaryStdIO(); b.lastModel = v }
