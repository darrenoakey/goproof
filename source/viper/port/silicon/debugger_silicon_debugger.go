// Source: Silicon src/main/scala/debugger/SiliconDebugger.scala

package silicon

import (
	"bufio"
	"fmt"
	"os"
	"strconv"
	"strings"
	"unicode/utf8"

	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// ProofObligation is the case class ProofObligation.
type ProofObligation struct {
	ProofObligationFields
	originalErrorInfo rt.Lazy[string]
}

// ProofObligationFields holds exactly the constructor parameters of ProofObligation.
type ProofObligationFields struct {
	s                   *State
	v                   Verifier
	proverEmits         []string
	preambleAssumptions []*DebugAxiom
	branchConditions    []Term
	branchConditionExps []rt.Tuple2[silver.Exp, silver.Exp]
	assumptionsExp      *InsertionOrderedSet[DebugExp]
	assertion           Term
	eAssertion          DebugExp
	timeout             rt.Option[int]
	printConfig         *DebugExpPrintConfiguration
	originalErrorReason silver.ErrorReason
	resolver            *DebugResolver
	translator          *DebugTranslator
}

// NewProofObligation constructs a ProofObligation.
func NewProofObligation(s *State, v Verifier, proverEmits []string, preambleAssumptions []*DebugAxiom,
	branchConditions []Term, branchConditionExps []rt.Tuple2[silver.Exp, silver.Exp],
	assumptionsExp *InsertionOrderedSet[DebugExp], assertion Term, eAssertion DebugExp,
	timeout rt.Option[int], printConfig *DebugExpPrintConfiguration, originalErrorReason silver.ErrorReason,
	resolver *DebugResolver, translator *DebugTranslator) *ProofObligation {
	return newProofObligationFrom(ProofObligationFields{
		s: s, v: v, proverEmits: proverEmits, preambleAssumptions: preambleAssumptions,
		branchConditions: branchConditions, branchConditionExps: branchConditionExps,
		assumptionsExp: assumptionsExp, assertion: assertion, eAssertion: eAssertion,
		timeout: timeout, printConfig: printConfig, originalErrorReason: originalErrorReason,
		resolver: resolver, translator: translator,
	})
}

func newProofObligationFrom(f ProofObligationFields) *ProofObligation {
	return &ProofObligation{ProofObligationFields: f}
}

// Copy is the copy method of the case class.
func (o *ProofObligation) Copy(set func(c *ProofObligationFields)) *ProofObligation {
	c := o.ProofObligationFields
	set(&c)
	return newProofObligationFrom(c)
}

func (*ProofObligation) ProductPrefix() string { return "ProofObligation" }
func (o *ProofObligation) ProductElements() []any {
	return []any{o.s, o.v, o.proverEmits, o.preambleAssumptions, o.branchConditions, o.branchConditionExps, o.assumptionsExp,
		o.assertion, o.eAssertion, o.timeout, o.printConfig, o.originalErrorReason, o.resolver, o.translator}
}

func (o *ProofObligation) S() *State                          { return o.s }
func (o *ProofObligation) V() Verifier                        { return o.v }
func (o *ProofObligation) ProverEmits() []string              { return o.proverEmits }
func (o *ProofObligation) PreambleAssumptions() []*DebugAxiom { return o.preambleAssumptions }
func (o *ProofObligation) BranchConditions() []Term           { return o.branchConditions }
func (o *ProofObligation) BranchConditionExps() []rt.Tuple2[silver.Exp, silver.Exp] {
	return o.branchConditionExps
}
func (o *ProofObligation) AssumptionsExp() *InsertionOrderedSet[DebugExp] { return o.assumptionsExp }
func (o *ProofObligation) Assertion() Term                                { return o.assertion }
func (o *ProofObligation) EAssertion() DebugExp                           { return o.eAssertion }
func (o *ProofObligation) Timeout() rt.Option[int]                        { return o.timeout }
func (o *ProofObligation) PrintConfig() *DebugExpPrintConfiguration       { return o.printConfig }
func (o *ProofObligation) OriginalErrorReason() silver.ErrorReason        { return o.originalErrorReason }
func (o *ProofObligation) Resolver() *DebugResolver                       { return o.resolver }
func (o *ProofObligation) Translator() *DebugTranslator                   { return o.translator }

// RemoveAssumptions is ProofObligation.removeAssumptions.
func (o *ProofObligation) RemoveAssumptions(ids []int) *ProofObligation {
	newAssumptionsExp := InsertionOrderedSetObj_Apply[DebugExp]()
	for _, a := range o.assumptionsExp.Iterator() {
		if !rt.Contains(ids, a.Id()) {
			newAssumptionsExp = newAssumptionsExp.Incl(a.RemoveChildrenById(ids))
		}
	}
	return o.Copy(func(c *ProofObligationFields) { c.assumptionsExp = newAssumptionsExp })
}

func (o *ProofObligation) originalErrorInfoStr() string {
	return o.originalErrorInfo.Get(func() string {
		member := ""
		if m, ok := o.s.CurrentMember().Unpack(); ok {
			member = " (inside " + m.Name() + ")"
		}
		return "Original Error: " +
			"\n\t\t" + rt.Str(o.originalErrorReason.Pos()) +
			member +
			"\n\t\t" + o.originalErrorReason.ReadableMessage() + "\n\n"
	})
}

func (o *ProofObligation) storeString() string {
	if o.printConfig.PrintInternalTermRepresentation() {
		return "Store:\n\t\t" + rt.MkString(rt.Map1(o.s.G().Values().Entries(), func(v rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) string {
			return fmt.Sprintf("%s -> %s", rt.Str(v.F1), rt.Str(v.F2.F1))
		}), "", "\n\t\t", "") + "\n\n"
	}
	return "Store:\n\t\t" + rt.MkString(rt.Map1(o.s.G().Values().Entries(), func(v rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) string {
		return fmt.Sprintf("%s -> %s", rt.Str(v.F1), rt.Str(v.F2.F2.Get()))
	}), "", "\n\t\t", "") + "\n\n"
}

func (o *ProofObligation) causeToString(cause HeapCause) string {
	switch c := cause.(type) {
	case *InhalePreT:
		return "inhale precondition"
	case *ExhalePostT:
		return "exhale postcondition"
	case *InhaleInvT:
		return "inhale loop invariants"
	case *ExhaleInvT:
		return "exhale loop invariants"
	case *StateMergeT:
		return "merge framed heap or branches"
	case *CreateLabelT:
		return "heap label"
	case *StateConsolidationT:
		return "state consolidation"
	case *ExecStmt:
		return "\"" + rt.Str(c.stmt) + "\""
	case *EvalExp:
		return "\"" + rt.Str(c.exp) + "\""
	default:
		panic(rt.NewMatchError(cause))
	}
}

func (o *ProofObligation) heapChunksString(h Heap, isIntermediateHeap bool) string {
	tabs := "\t\t"
	if isIntermediateHeap {
		tabs = "\t\t\t"
	}
	chunks := h.Values()
	if len(chunks) == 0 {
		return tabs + "(Empty heap)\n"
	}
	out := ""
	for _, c := range chunks {
		out += tabs + o.chunkString(c) + "\n"
	}
	return out
}

func (o *ProofObligation) debugHeapString(label string, heapRecord *HeapRecord) string {
	condString := ""
	if len(heapRecord.branchConds) > 0 {
		condString = "\tNew branch conditions: " + rt.MkString(rt.Map1(heapRecord.branchConds, func(bc rt.Tuple2[silver.Exp, Term]) string {
			return rt.Str(bc.F1)
		}), "", ", ", "") + "\n"
	}
	intermediate := ""
	for _, kv := range heapRecord.intermediateHeaps.Entries() {
		intermediate += o.intermediateHeapString(kv.F1, kv.F2) + "\n"
	}
	return "Heap " + label + ":\n" +
		"\tParent: " + heapRecord.parentLabel + "\n" +
		"\tCause: " + o.causeToString(heapRecord.cause) + "\n" +
		condString +
		o.heapChunksString(heapRecord.heap, false) + "\n" +
		intermediate
}

func (o *ProofObligation) intermediateHeapString(label string, heapRecord *IntermediateHeapRecord) string {
	condString := ""
	if len(heapRecord.newBranchConds) > 0 {
		condString = "\t\tNew branch conditions: " + rt.MkString(rt.Map1(heapRecord.newBranchConds, func(bc rt.Tuple2[silver.Exp, Term]) string {
			return rt.Str(bc.F1)
		}), "", ", ", "") + "\n"
	}
	causeString := ""
	if cause, ok := heapRecord.intermediateCause.Unpack(); ok {
		causeString = "\t\tCause: " + o.causeToString(cause) + "\n"
	}
	return "\tIntermediate heap " + label + ":\n" +
		causeString +
		condString +
		o.heapChunksString(heapRecord.heap, true)
}

// temporaryRecord is State.TemporaryRecord: (label, cause, pcs, intermediate heaps).
type temporaryRecord = rt.Tuple4[string, HeapCause, PathConditionStack, rt.Map[string, *IntermediateHeapRecord]]

func (o *ProofObligation) tempHeapString(tempRecord rt.Option[temporaryRecord]) string {
	if tr, ok := tempRecord.Unpack(); ok {
		heaps := ""
		for _, kv := range tr.F4.Entries() {
			heaps += o.intermediateHeapString(kv.F1, kv.F2) + "\n"
		}
		return "Current intermediate heaps:\n" +
			"\tParent: " + tr.F1 + "\n" +
			"\tCause: " + o.causeToString(tr.F2) + "\n\n" +
			heaps
	}
	return ""
}

func (o *ProofObligation) heapString() string {
	if !o.printConfig.PrintOldHeaps() {
		return "Heap:\n" + o.heapChunksString(o.s.H(), false) + "\n"
	}
	currLabel := ""
	if l, ok := o.v.GetDebugHeapLabel(o.s, rt.None[Heap]()).Unpack(); ok {
		currLabel = " (" + l + ")"
	}
	out := "Current Heap" + currLabel + ":\n" + o.heapChunksString(o.s.H(), false) + "\n"
	for _, kv := range o.s.DebugOldHeaps().Entries() {
		out += o.debugHeapString(kv.F1, kv.F2)
	}
	out += o.tempHeapString(o.s.TemporaryHeapRecord())
	return out
}

// simplifyExp is `simplify[N <: Node](n: N): N` at the only type it is used with.
func (o *ProofObligation) simplifyExp(n silver.Exp) silver.Exp {
	return silver.Simplifier.Simplify[silver.Exp](n, true)
}

func (o *ProofObligation) branchConditionString() string {
	if o.printConfig.PrintInternalTermRepresentation() {
		bcs := make([]Term, 0)
		for _, bc := range o.branchConditions {
			if !rt.Equal(bc, TrueObj) {
				bcs = append(bcs, bc)
			}
		}
		bcString := "(none)"
		if len(bcs) > 0 {
			bcString = rt.MkString(bcs, "", "\n\t\t", "")
		}
		return "Branch Conditions:\n\t\t" + bcString + "\n\n"
	}
	bcs := make([]silver.Exp, 0)
	for _, bc := range o.branchConditionExps {
		s := o.simplifyExp(bc.F2)
		if !rt.Equal(s, silver.NewTrueLit(silver.NoPosition, silver.NoInfo, silver.NoTrafos)) {
			bcs = append(bcs, s)
		}
	}
	bcString := "(none)"
	if len(bcs) > 0 {
		bcString = rt.MkString(bcs, "", "\n\t\t", "")
	}
	return "Branch Conditions:\n\t\t" + bcString + "\n\n"
}

func (o *ProofObligation) chunkString(c Chunk) string {
	if o.printConfig.PrintInternalTermRepresentation() {
		return rt.Str(c)
	}
	switch bc := c.(type) {
	case *BasicChunk:
		snapExpString := ""
		if e, ok := bc.SnapExp().Unpack(); ok {
			snapExpString = " -> " + rt.Str(o.simplifyExp(e))
		}
		if bc.ResourceID() == FieldID {
			head := bc.ArgsExp().Get()[0]
			return fmt.Sprintf("acc(%s.%s, %s)%s", rt.Str(head), rt.Str(bc.Id()),
				rt.Str(o.simplifyExp(bc.PermExp().Get())), snapExpString)
		}
		if bc.ResourceID() == PredicateID {
			return fmt.Sprintf("acc(%s(%s), %s)", rt.Str(bc.Id()),
				rt.MkString(bc.ArgsExp().ToSeq(), "", ", ", "") /* mkString of the Option */, rt.Str(o.simplifyExp(bc.PermExp().Get())))
		}
	case *MagicWandChunk:
		shape := bc.id.GhostFreeWand()
		expBindings := rt.EmptyMap[silver.Exp, silver.Node]()
		for _, b := range bc.bindings.Entries() {
			expBindings = expBindings.Updated(b.F1, b.F2.F2.Get())
		}
		instantiated := silver.Node_Replace2[silver.Exp](shape, expBindings)
		return fmt.Sprintf("acc(%s, %s)", rt.Str(instantiated), rt.Str(o.simplifyExp(bc.PermExp().Get())))
	case *QuantifiedFieldChunk:
		if qfc, ok := bc.SingletonRcvrExp().Unpack(); ok {
			receiver := o.simplifyExp(qfc)
			quantVars := bc.QuantifiedVarExps().Get()
			perm := o.simplifyExp(bc.PermExp().Get().Replace(quantVars[0].LocalVar(), receiver).(silver.Exp))
			return fmt.Sprintf("acc(%s.%s, %s)", rt.Str(receiver), rt.Str(bc.Id()), rt.Str(perm))
		}
		varsString := rt.MkString(rt.Map1(bc.QuantifiedVarExps().Get(), func(v *silver.LocalVarDecl) string {
			return fmt.Sprintf("%s: %s", v.Name(), rt.Str(v.Typ()))
		}), "", ", ", "")
		qvarsString := "forall " + rt.MkString(rt.Map1(bc.Invs()[0].qvarExps.Get(), func(v *silver.LocalVarDecl) string {
			return fmt.Sprintf("%s: %s", v.Name(), rt.Str(v.Typ()))
		}), "", ", ", "")
		qvars := bc.QuantifiedVarExps().Get()
		invs := bc.Invs()[0].invertibleExps.Get()
		varsEqualString := rt.MkString(rt.Map1(rt.Zip(qvars, invs), func(v rt.Tuple2[*silver.LocalVarDecl, silver.Exp]) string {
			return fmt.Sprintf("%s == %s", v.F1.Name(), rt.Str(o.simplifyExp(v.F2)))
		}), "", " && ", "")
		return fmt.Sprintf("forall %s :: %s :: %s ==> acc(%s.%s, %s)", varsString, qvarsString, varsEqualString,
			qvars[0].Name(), rt.Str(bc.Id()), rt.Str(o.simplifyExp(bc.PermExp().Get())))
	case *QuantifiedPredicateChunk:
		if sa, ok := bc.SingletonArgExps().Unpack(); ok {
			return fmt.Sprintf("acc(%s(%s), %s)", rt.Str(bc.Id()),
				rt.MkString(rt.Map1(sa, func(e silver.Exp) string { return rt.Str(o.simplifyExp(e)) }), "", ", ", ""),
				rt.Str(o.simplifyExp(bc.PermExp().Get())))
		}
		varsString := rt.MkString(rt.Map1(bc.QuantifiedVarExps().Get(), func(v *silver.LocalVarDecl) string {
			return fmt.Sprintf("%s: %s", v.Name(), rt.Str(v.Typ()))
		}), "", ", ", "")
		qvarsString := "forall " + rt.MkString(rt.Map1(bc.Invs()[0].qvarExps.Get(), func(v *silver.LocalVarDecl) string {
			return fmt.Sprintf("%s: %s", v.Name(), rt.Str(v.Typ()))
		}), "", ", ", "")
		qvars := bc.QuantifiedVarExps().Get()
		invs := bc.Invs()[0].invertibleExps.Get()
		varsEqualString := rt.MkString(rt.Map1(rt.Zip(qvars, invs), func(v rt.Tuple2[*silver.LocalVarDecl, silver.Exp]) string {
			return fmt.Sprintf("%s == %s", v.F1.Name(), rt.Str(o.simplifyExp(v.F2)))
		}), "", " && ", "")
		return fmt.Sprintf("forall %s :: %s :: %s ==> acc(%s(%s), %s)", varsString, qvarsString, varsEqualString,
			rt.Str(bc.Id()), rt.MkString(rt.Map1(qvars, func(v *silver.LocalVarDecl) string { return v.Name() }), "", ", ", ""),
			rt.Str(o.simplifyExp(bc.PermExp().Get())))
	case *QuantifiedMagicWandChunk:
		shape := bc.id.GhostFreeWand()
		if sa, ok := bc.SingletonArgExps().Unpack(); ok {
			subs := shape.SubexpressionsToEvaluate(o.s.Program())
			m := rt.EmptyMap[silver.Exp, silver.Node]()
			for i, e := range subs {
				if i < len(sa) {
					m = m.Updated(e, o.simplifyExp(sa[i]))
				}
			}
			instantiated := silver.Node_Replace2[silver.Exp](shape, m)
			repMap := rt.EmptyMap[*silver.LocalVar, silver.Node]()
			qvars := bc.QuantifiedVarExps().Get()
			for i, e := range qvars {
				if i < len(sa) {
					repMap = repMap.Updated(e.LocalVar(), sa[i])
				}
			}
			permReplaced := o.simplifyExp(silver.Node_Replace2(silver.Node(bc.PermExp().Get()), repMap).(silver.Exp))
			return fmt.Sprintf("acc(%s, %s)", rt.Str(instantiated), rt.Str(permReplaced))
		}
		varsString := rt.MkString(rt.Map1(bc.QuantifiedVarExps().Get(), func(v *silver.LocalVarDecl) string {
			return fmt.Sprintf("%s: %s", v.Name(), rt.Str(v.Typ()))
		}), "", ", ", "")
		qvarsString := "forall " + rt.MkString(rt.Map1(bc.Invs()[0].qvarExps.Get(), func(v *silver.LocalVarDecl) string {
			return fmt.Sprintf("%s: %s", v.Name(), rt.Str(v.Typ()))
		}), "", ", ", "")
		qvars := bc.QuantifiedVarExps().Get()
		invs := bc.Invs()[0].invertibleExps.Get()
		varsEqualString := rt.MkString(rt.Map1(rt.Zip(qvars, invs), func(v rt.Tuple2[*silver.LocalVarDecl, silver.Exp]) string {
			return fmt.Sprintf("%s == %s", v.F1.Name(), rt.Str(o.simplifyExp(v.F2)))
		}), "", " && ", "")
		subs := shape.SubexpressionsToEvaluate(o.s.Program())
		m := rt.EmptyMap[silver.Exp, silver.Node]()
		for i, e := range subs {
			if i < len(invs) {
				m = m.Updated(e, o.simplifyExp(invs[i]))
			}
		}
		instantiated := silver.Node_Replace2[silver.Exp](shape, m)
		return fmt.Sprintf("forall %s :: %s :: %s ==> acc(%s, %s)", varsString, qvarsString, varsEqualString,
			rt.Str(instantiated), rt.Str(o.simplifyExp(bc.PermExp().Get())))
	}
	panic(rt.NewMatchError(c))
}

func (o *ProofObligation) assumptionString() string {
	filteredAssumptions := make([]DebugExp, 0)
	for _, d := range o.assumptionsExp.Iterator() {
		if !d.IsInternal() || o.printConfig.IsPrintInternalEnabled() {
			filteredAssumptions = append(filteredAssumptions, d)
		}
	}
	if len(filteredAssumptions) > 0 {
		out := "Assumptions: "
		for _, de := range filteredAssumptions {
			out += de.String3(o.printConfig)
		}
		return out + "\n\n"
	}
	return ""
}

func (o *ProofObligation) declarationsString() string {
	if o.printConfig.IsPrintAxiomsEnabled() && len(o.proverEmits) > 0 {
		out := "Declarations: "
		for _, d := range o.proverEmits {
			out += "\n\t" + d
		}
		return out + "\n\n"
	}
	return ""
}

func (o *ProofObligation) axiomsString() string {
	if o.printConfig.IsPrintAxiomsEnabled() && len(o.preambleAssumptions) > 0 {
		out := "Axioms: "
		for i, d := range o.preambleAssumptions {
			out += "\n\t[A" + strconv.Itoa(i) + "] " + d.String()
		}
		return out + "\n\n"
	}
	return ""
}

func (o *ProofObligation) assertionString() string {
	if o.eAssertion.FinalExp().IsDefined() {
		return "Assertion:\n\t" + o.eAssertion.String() + "\n\n"
	}
	return o.eAssertion.Description().Get()
}

func (o *ProofObligation) String() string {
	return "\n" + o.originalErrorInfoStr() + o.branchConditionString() + o.storeString() + o.heapString() +
		o.axiomsString() + o.declarationsString() + o.assumptionString() + o.assertionString()
}

// SiliconDebugger is the class SiliconDebugger.
type SiliconDebugger struct {
	verificationResults []VerificationResult
	identifierFactory   IdentifierFactory
	reporter            silver.Reporter
	resolver            *silver.Resolver
	pprogram            *silver.PProgram
	translator          *silver.Translator
	mainVerifier        MainVerifier
	failures            []*Failure
	counter             int
	lastSolverOptions   rt.Option[string]
}

// NewSiliconDebugger constructs a SiliconDebugger.
func NewSiliconDebugger(verificationResults []VerificationResult, identifierFactory IdentifierFactory,
	reporter silver.Reporter, resolver *silver.Resolver, pprogram *silver.PProgram,
	translator *silver.Translator, mainVerifier MainVerifier) *SiliconDebugger {
	x := &SiliconDebugger{
		verificationResults: verificationResults,
		identifierFactory:   identifierFactory,
		reporter:            reporter,
		resolver:            resolver,
		pprogram:            pprogram,
		translator:          translator,
		mainVerifier:        mainVerifier,
		lastSolverOptions:   rt.None[string](),
	}
	failures := make([]*Failure, 0)
	for _, r := range verificationResults {
		if f, ok := r.(*Failure); ok {
			failures = append(failures, f)
		}
	}
	x.failures = failures
	return x
}

func (d *SiliconDebugger) Failures() []*Failure                     { return d.failures }
func (d *SiliconDebugger) Counter() int                             { return d.counter }
func (d *SiliconDebugger) SetCounter(v int)                         { d.counter = v }
func (d *SiliconDebugger) LastSolverOptions() rt.Option[string]     { return d.lastSolverOptions }
func (d *SiliconDebugger) SetLastSolverOptions(v rt.Option[string]) { d.lastSolverOptions = v }

func (d *SiliconDebugger) StartDebugger() {
	if !VerifierObj.Config().EnableDebugging().Apply() {
		d.println("Debugging mode is disabled")
		return
	}

	if len(d.failures) == 0 {
		d.println("No failures found. Debugging mode terminated.")
		return
	}

	for {
		for idx, f := range d.failures {
			d.println(fmt.Sprintf("[%d]: %s (%s)\n", idx, f.Message().Reason().ReadableMessage(), rt.Str(f.Message().Reason().Pos())))
		}
		if len(d.failures) == 1 {
			obl := d.getObligationByIndex(0)
			d.initializeAndDebugObligation(obl)
			return
		}
		d.println(fmt.Sprintf("Which verification result do you want to debug next [0 - %d] (or q to quit):", len(d.failures)-1))
		userInput := readLine()
		if strings.EqualFold(userInput, "q") || strings.EqualFold(userInput, "quit") {
			return
		}
		idx := -1
		if v, ok := debugExpParseIntOption(userInput); ok {
			idx = v
		}
		obl := d.getObligationByIndex(idx)
		d.initializeAndDebugObligation(obl)
	}
}

func (d *SiliconDebugger) initializeAndDebugObligation(oblOption rt.Option[*ProofObligation]) {
	if obl, ok := oblOption.Unpack(); ok {
		d.initTypechecker(obl, obl.eAssertion.FinalExp())
		obl1 := d.initVerifier(obl, "Z3", VerifierObj.Config().ProverArgs())
		d.debugProofObligation(obl1)
	} else {
		d.println("Debug mode for this obligation are not available")
	}
}

func (d *SiliconDebugger) getObligationByIndex(idx int) rt.Option[*ProofObligation] {
	if 0 <= idx && idx < len(d.failures) {
		d.println(fmt.Sprintf("\nVerification result %d:", idx))
		currResult := d.failures[idx]
		failureContexts := make([]*SiliconDebuggingFailureContext, 0)
		for _, fc := range currResult.Message().FailureContexts() {
			if c, ok := fc.(*SiliconDebuggingFailureContext); ok {
				failureContexts = append(failureContexts, c)
			}
		}

		if len(failureContexts) == 0 {
			d.println("Debugging results are not available. No failure context found.")
			return rt.None[*ProofObligation]()
		}
		failureContext := failureContexts[0]
		if failureContext.State().IsEmpty() || failureContext.Verifier().IsEmpty() {
			d.println("State or verifier not found.")
			return rt.None[*ProofObligation]()
		}

		obl := NewProofObligation(failureContext.State().Get(), failureContext.Verifier().Get(),
			failureContext.ProverDecls(), failureContext.PreambleAssumptions(),
			failureContext.BranchConditions(), failureContext.BranchConditionExps(), failureContext.Assumptions(),
			failureContext.FailedAssertion(), failureContext.FailedAssertionExp(), rt.None[int](),
			NewDebugExpPrintConfiguration(), currResult.Message().Reason(),
			NewDebugResolver(d.pprogram, d.resolver.Names()),
			NewDebugTranslator(d.pprogram, d.translator.GetMembers()))
		d.println(fmt.Sprintf("Current obligation:\n%s", obl.String()))
		return rt.Some(obl)
	}
	return rt.None[*ProofObligation]()
}

func (d *SiliconDebugger) initTypechecker(obl *ProofObligation, failedAssertion rt.Option[silver.Exp]) {
	var failedPExp rt.Option[silver.PNode] = rt.None[silver.PNode]()
	if fa, ok := failedAssertion.Unpack(); ok {
		if spi, ok2 := silver.Info_GetUniqueInfo[*silver.SourcePNodeInfo](
			fa.Info()).Unpack(); ok2 {
			failedPExp = rt.Some[silver.PNode](spi.SourcePNode())
		}
	}
	for failedPExp.IsDefined() {
		if _, ok := failedPExp.Get().(silver.PScope); ok {
			break
		}
		failedPExp = failedPExp.Get().GetParent()
	}
	if fp, ok := failedPExp.Unpack(); ok {
		obl.resolver.typechecker.SetCurMember(fp.(silver.PScope))
	} else {
		d.println("Could not determine the scope for typechecking.")
	}

	debugVariableTypes := rt.EmptyMap[string, silver.PType]()
	for _, kv := range obl.v.Decider().DebugVariableTypes().Entries() {
		debugVariableTypes = debugVariableTypes.Updated(Ast.SimplifyVariableName(kv.F1), kv.F2)
	}
	obl.resolver.typechecker.SetDebugVariableTypes(debugVariableTypes)
}

func (d *SiliconDebugger) initVerifier(obl *ProofObligation, proverName string, userArgsString rt.Option[string]) *ProofObligation {
	v := NewWorkerVerifier(d.mainVerifier, obl.v.UniqueId(), silver.NoopReporter, false)
	d.counter++
	v.Start()
	v.Decider().CreateProver(proverName, userArgsString)
	v.Decider().Prover().Emit2(obl.proverEmits)

	for _, a := range obl.preambleAssumptions {
		v.Decider().Prover().AssumeAxioms(a.terms, a.description)
	}

	d.println("Initializing prover...")
	for _, debugExp := range obl.assumptionsExp.Iterator() {
		v.Decider().DebuggerAssume(debugExp.GetAllTerms(debugExpSet{}), debugExp)
	}
	return obl.Copy(func(c *ProofObligationFields) { c.v = v })
}

func (d *SiliconDebugger) debugProofObligation(originalObl *ProofObligation) {
	obl := originalObl

	for {
		d.println("\nEnter 'q' to quit, 'z' to zoom in on (i.e., show all children of) an assumption, " +
			"'r' to reset the proof obligation, 'ra' to remove assumptions, 'af' to add free assumptions, " +
			"'ap' prove additional assumptions, 'p' to execute proof, 'c' to change print configuration, " +
			"'s' to change the SMT solver, 't' to change the timeout")
		quit := false
		func() {
			defer func() {
				if e := recover(); e != nil {
					d.println(fmt.Sprintf("Unexpected error: %s. \nTry again", throwableMessage(rt.AsError(e))))
				}
			}()
			userInput := readLine()
			switch strings.ToLower(userInput) {
			case "q", "quit":
				quit = true
				return
			case "z", "zoom":
				d.showAssumptions(obl)
			case "r", "reset":
				d.lastSolverOptions = rt.None[string]()
				obl = originalObl
				d.initVerifier(obl, obl.v.Decider().Prover().Name(), d.lastSolverOptions)
				d.println(fmt.Sprintf("Current obligation:\n%s", obl.String()))
			case "ra", "remove", "remove assumption":
				obl = d.removeAssumptions(obl)
				d.println(fmt.Sprintf("Current obligation:\n%s", obl.String()))
			case "af", "assume", "add free assumption":
				obl = d.addAssumptions(obl, true)
				d.println(fmt.Sprintf("Current obligation:\n%s", obl.String()))
			case "ap", "assert", "add and prove assumption":
				obl = d.addAssumptions(obl, false)
				d.println(fmt.Sprintf("Current obligation:\n%s", obl.String()))
			//case "ass" | "assertion" | "set assertion" =>
			//  obl = chooseAssertion(obl)
			//  println(s"Current obligation:\n$obl")
			//  assertProofObligation(obl)
			case "p", "prove":
				d.assertProofObligation(obl)
			case "c", "config":
				d.changePrintConfiguration(obl)
				d.println(fmt.Sprintf("Current obligation:\n%s", obl.String()))
			case "s", "solver", "choose different SMT solver" /* as upstream, never matches the lower-cased input */:
				obl = d.changeSolver(obl)
			case "t", "timeout":
				obl = d.setTimeout(obl)
			//case "print" =>
			//  printSingleAssumption(obl)
			default:
				d.println("Invalid input!")
			}
		}()
		if quit {
			return
		}
	}
}

func (d *SiliconDebugger) setTimeout(obl *ProofObligation) *ProofObligation {
	d.println("Enter new timeout in ms, 0 for no timeout:")
	timeoutInput, _ := readLineOrNull() // Integer.parseUnsignedInt rejects null like any other invalid number
	if timeoutInt, ok := parseUnsignedInt(timeoutInput); ok {
		if timeoutInt == 0 {
			return obl.Copy(func(c *ProofObligationFields) { c.timeout = rt.None[int]() })
		}
		return obl.Copy(func(c *ProofObligationFields) { c.timeout = rt.Some(timeoutInt) })
	}
	d.println("Invalid timeout value.")
	return obl
}

func (d *SiliconDebugger) changeSolver(obl *ProofObligation) *ProofObligation {
	d.println(fmt.Sprintf("Enter SMT solver to use. Options are %s, %s:", Z3ProverStdIOObj.Name(), Cvc5ProverStdIOObj.Name()))
	solverNameInput, _ := readLineOrNull() // null matches no prover name
	switch solverNameInput {
	case Z3ProverStdIOObj.Name(), Cvc5ProverStdIOObj.Name():
		d.println("Enter any additional command line options for the prover, separated by spaces:")
		solverArgsInput := readLine()
		var solverArgsString rt.Option[string] = rt.None[string]()
		if solverArgsInput != "" {
			solverArgsString = rt.Some(solverArgsInput)
		}
		d.lastSolverOptions = solverArgsString
		return d.initVerifier(obl, solverNameInput, solverArgsString)
	default:
		d.println("Invalid prover name.")
		return obl
	}
}

func (d *SiliconDebugger) showAssumptions(obl *ProofObligation) {
	d.println("Enter the assumption you want to zoom in on:")
	userInput := readLine()
	if id, ok := debugExpParseIntOption(proverStdIOTrim(userInput)); ok {
		toSearch := obl.assumptionsExp.Iterator()
		var found rt.Option[DebugExp] = rt.None[DebugExp]()
		for i := 0; found.IsEmpty() && i < len(toSearch); i++ {
			found = toSearch[i].GetExpWithId(id, debugExpSet{})
		}
		if f, ok := found.Unpack(); ok {
			filteredChildren := make([]DebugExp, 0)
			for _, dd := range f.Children().Iterator() {
				if !dd.IsInternal() || obl.printConfig.IsPrintInternalEnabled() {
					filteredChildren = append(filteredChildren, dd)
				}
			}
			if len(filteredChildren) > 0 {
				out := ""
				for _, de := range filteredChildren {
					out += de.String3(obl.printConfig)
				}
				d.println(fmt.Sprintf("%s\n\n", out))
			}
		} else {
			d.println("Assumption not found")
		}
	} else {
		d.println("Invalid input")
	}
}

func (d *SiliconDebugger) removeAssumptions(obl *ProofObligation) *ProofObligation {
	d.println("Enter the assumptions you want to remove:")
	userInput := readLine()
	indices := make([]int, 0)
	for _, s := range strings.Split(userInput, ",") {
		if i, ok := debugExpParseIntOption(proverStdIOTrim(s)); ok {
			indices = append(indices, i)
		}
	}
	d.println("Removing assumptions with IDs " + rt.MkString(indices, "", ",", ""))
	oblTmp := obl.RemoveAssumptions(indices)
	return d.initVerifier(oblTmp, obl.v.Decider().Prover().Name(), d.lastSolverOptions)
}

func (d *SiliconDebugger) addAssumptions(obl *ProofObligation, free bool) *ProofObligation {
	d.println("Enter the assumption you want to add or s(skip):")
	userInput := readLine()
	if userInput == "" || strings.EqualFold(userInput, "s") || strings.EqualFold(userInput, "skip") {
		return obl
	}
	assumptionE := d.translateStringToExp(userInput, obl)
	if res, ok := d.evalAssumption(assumptionE, obl, free, obl.v).Unpack(); ok {
		resS, resT, resE, evalAssumptions := res.F1, res.F2, res.F3, res.F4
		allAssumptions := obl.assumptionsExp
		for _, e := range evalAssumptions.Iterator() {
			allAssumptions = allAssumptions.Incl(e)
		}
		allAssumptions = allAssumptions.Incl(DebugExpObj.CreateInstance7(assumptionE, resE).WithTerm(resT))
		return obl.Copy(func(c *ProofObligationFields) {
			c.s = resS
			c.assumptionsExp = allAssumptions
		})
	}
	return obl
}

func (d *SiliconDebugger) chooseAssertion(obl *ProofObligation) *ProofObligation {
	d.println("Enter the assertion or s(skip) to assert the previous assertion again:")
	userInput := readLine()
	if strings.EqualFold(userInput, "s") || strings.EqualFold(userInput, "skip") {
		return obl
	}
	assertionE := d.translateStringToExp(userInput, obl)
	var resT Term
	var resE silver.Exp
	var resV Verifier
	pve := silver.PartialVerificationErrorObj.Apply(func(r silver.ErrorReason) silver.VerificationError {
		return silver.NewContractNotWellformed(assertionE, r, false)
	})
	verificationResult := Evaluator.Eval3(obl.s, assertionE, pve, obl.v, NoopAnalysisInfos,
		func(newS *State, t Term, newE rt.Option[silver.Exp], newV Verifier) VerificationResult {
			_ = newS
			resT = t
			resE = newE.Get()
			resV = newV
			return NewSuccess()
		})
	if _, ok := verificationResult.(*Success); ok {
		return obl.Copy(func(c *ProofObligationFields) {
			c.assumptionsExp = resV.Decider().Pcs().AssumptionExps()
			c.assertion = resT
			c.eAssertion = DebugExpObj.CreateInstance7(resE, resE)
			c.v = resV
		})
	}
	panic(newUnknownError("Error while evaluating expression: " + rt.Str(verificationResult)))
}

func (d *SiliconDebugger) translateStringToExp(str string, obl *ProofObligation) silver.Exp {
	parseToPExp := func() silver.PExp {
		var pexp silver.PExp
		func() {
			defer func() {
				if e := recover(); e != nil {
					d.println(fmt.Sprintf("Error while parsing %s: %s", str, throwableMessage(rt.AsError(e))))
					panic(e)
				}
			}()
			fp := NewDebugParser()
			fp.SetLine_offset([]int{0, utf8.RuneCountInString(str) + 1})
			fp.SetFile_(rt.NewPath("userInput"))
			parsedExp := fastparseParseDebugExp(str, fp)
			pexp = parsedExp
		}()
		return pexp
	}

	typecheckPExp := func(pexp silver.PExp) {
		func() {
			defer func() {
				if e := recover(); e != nil {
					d.println(fmt.Sprintf("Error while typechecking %s: %s", str, throwableMessage(rt.AsError(e))))
					panic(e)
				}
			}()
			obl.resolver.typechecker.Names().Check(pexp, rt.None[silver.PNode](), obl.resolver.typechecker.CurMember())
			obl.resolver.typechecker.Check7(pexp, silver.NewPPrimitiv[*silver.BoolObjT](silver.NewPReserved(silver.BoolObj, rt.T2[silver.Position, silver.Position](silver.NoPosition, silver.NoPosition)), rt.T2[silver.Position, silver.Position](silver.NoPosition, silver.NoPosition)))
		}()
		if len(obl.resolver.Messages()) > 0 {
			msg := rt.MkString(obl.resolver.Messages(), "", "\n\t", "")
			obl.resolver.Names().SetMessages([]*silver.FastMessage{})
			obl.resolver.typechecker.SetMessages([]*silver.FastMessage{})
			panic(newUnknownError("Error while typechecking:\n\t " + msg))
		}
	}

	translatePExp := func(pexp silver.PExp) silver.Exp {
		var res silver.Exp
		func() {
			defer func() {
				if e := recover(); e != nil {
					d.println(fmt.Sprintf("Error while translating %s: %s", str, throwableMessage(rt.AsError(e))))
					panic(e)
				}
			}()
			res = obl.translator.Exp(pexp)
		}()
		return res
	}

	pexp := parseToPExp()
	typecheckPExp(pexp)
	return translatePExp(pexp)
}

func (d *SiliconDebugger) evalAssumption(e silver.Exp, obl *ProofObligation, isFree bool, v Verifier) rt.Option[rt.Tuple4[*State, Term, silver.Exp, *InsertionOrderedSet[DebugExp]]] {
	var resT Term
	var resS *State
	var resE silver.Exp
	var resV Verifier
	var evalPcs RecordedPathConditions
	pve := silver.PartialVerificationErrorObj.Apply(func(r silver.ErrorReason) silver.VerificationError {
		return silver.NewContractNotWellformed(e, r, false)
	})
	beforeEval := v.Decider().SetPathConditionMark()
	verificationResult := Evaluator.Eval3(obl.s, e, pve, v, v.Decider().DefaultAnalysisInfos(),
		func(newS *State, t Term, newE rt.Option[silver.Exp], newV Verifier) VerificationResult {
			resS = newS
			resT = t
			resE = newE.Get()
			resV = newV
			evalPcs = newV.Decider().Pcs().After(beforeEval)
			return NewSuccess()
		})

	if _, ok := verificationResult.(*Success); ok {
		proved := isFree || resV.Decider().Prover().Assert(resT, rt.None[int]())
		if proved {
			d.println("Assumption was added successfully!")
			resV.(WorkerVerifier).Decider().DebuggerAssume([]Term{resT}, nil)
			return rt.Some(rt.T4[*State, Term, silver.Exp, *InsertionOrderedSet[DebugExp]](resS, resT, resE, evalPcs.AssumptionExps()))
		}
		d.println("Fail! Could not prove assumption. Skipping")
		return rt.None[rt.Tuple4[*State, Term, silver.Exp, *InsertionOrderedSet[DebugExp]]]()
	}
	d.println("Error while evaluating expression: " + rt.Str(verificationResult))
	return rt.None[rt.Tuple4[*State, Term, silver.Exp, *InsertionOrderedSet[DebugExp]]]()
}

func (d *SiliconDebugger) assertProofObligation(obl *ProofObligation) {
	verificationResult := obl.v.Decider().Prover().Assert(obl.assertion, obl.timeout)
	if verificationResult {
		d.println("PASS: Proving obligation was successful.\n")
	} else {
		d.println("FAIL: Proving obligation failed.\n")
	}
}

func (d *SiliconDebugger) changePrintConfiguration(obl *ProofObligation) {
	d.println(fmt.Sprintf("Current configuration:\n%s", obl.printConfig.String()))
	d.println("Enter the new value for isPrintInternalEnabled:")
	switch strings.ToLower(readLine()) {
	case "true", "1", "t":
		obl.printConfig.SetIsPrintInternalEnabled(true)
	case "false", "0", "f":
		obl.printConfig.SetIsPrintInternalEnabled(false)
	}

	d.println("Enter the new value for nChildrenToShow:")
	if value, ok := debugExpParseIntOption(readLine()); ok {
		obl.printConfig.SetNChildrenToShow(value)
	}

	d.println("Enter the new value for printHierarchyLevel:")
	obl.printConfig.SetPrintHierarchyLevel(readLine())

	d.println("Enter the new value for isPrintAxiomsEnabled:")
	switch strings.ToLower(readLine()) {
	case "true", "1", "t":
		obl.printConfig.SetIsPrintAxiomsEnabled(true)
	case "false", "0", "f":
		obl.printConfig.SetIsPrintAxiomsEnabled(false)
	}

	d.println("Enter the new value for printInternalTermRepresentation:")
	switch strings.ToLower(readLine()) {
	case "true", "1", "t":
		obl.printConfig.SetPrintInternalTermRepresentation(true)
	case "false", "0", "f":
		obl.printConfig.SetPrintInternalTermRepresentation(false)
	}

	d.println("Enter the new value for printOldHeaps:")
	switch strings.ToLower(readLine()) {
	case "true", "1", "t":
		obl.printConfig.SetPrintOldHeaps(true)
	case "false", "0", "f":
		obl.printConfig.SetPrintOldHeaps(false)
	}
}

func (d *SiliconDebugger) printSingleAssumption(obl *ProofObligation) {
	d.println("Enter the id of the assumption that should be printed:")
	userInput := readLine()
	if value, ok := debugExpParseIntOption(userInput); ok {
		for _, dd := range obl.assumptionsExp.Iterator() {
			if dd.Id() == value {
				d.println(dd.String3(obl.printConfig))
			}
		}
	}
}

// debuggerStdin is the reader behind scala.Console.in; it is shared since it buffers input beyond the current line.
var debuggerStdin = bufio.NewReader(os.Stdin)

// readLineOrNull is scala.io.StdIn.readLine: it reads one line from standard input without its terminator.
// The second result is false at the end of the input, where Scala returns null.
func readLineOrNull() (string, bool) {
	line, err := debuggerStdin.ReadString('\n')
	if err != nil && line == "" {
		return "", false
	}
	return strings.TrimSuffix(strings.TrimSuffix(line, "\n"), "\r"), true
}

// readLine is readLineOrNull for callers that dereference the result, which throws at the end of the input.
func readLine() string {
	line, ok := readLineOrNull()
	if !ok {
		panic(&rt.RuntimeException{Throwable: rt.NewThrowable("java.lang.NullPointerException", "null")})
	}
	return line
}

// println is Predef.println, which writes to standard output (the Go builtin writes to standard error).
func (d *SiliconDebugger) println(s string) { fmt.Println(s) }

// throwableMessage is Throwable.getMessage.
func throwableMessage(e error) string {
	if t, ok := e.(interface{ GetMessage() string }); ok {
		return t.GetMessage()
	}
	return e.Error()
}

func newUnknownError(msg string) error {
	return &rt.RuntimeException{Throwable: rt.NewThrowable("java.lang.UnknownError", msg)}
}

// parseUnsignedInt is Integer.parseUnsignedInt; values above Int.MaxValue wrap around as in Java.
func parseUnsignedInt(s string) (int, bool) {
	n, err := strconv.ParseUint(strings.TrimPrefix(s, "+"), 10, 32)
	if err != nil {
		return 0, false
	}
	return int(int32(uint32(n))), true
}

// fastparseParseDebugExp parses str with the DebugParser exp rule and returns the PExp.
func fastparseParseDebugExp(str string, fp *DebugParser) silver.PExp {
	parsed := fastparse.Parse(str, fp.Exp(), fp.Whitespace(), false, 0)
	if !parsed.IsSuccess() {
		// Parsed.get: throw new Exception("Parse Error, " + f.msg)
		msg := strings.TrimSuffix(strings.TrimPrefix(parsed.Failure().String(), "Parsed.Failure("), ")")
		panic(rt.NewException("Parse Error, " + msg))
	}
	return parsed.Value()
}
