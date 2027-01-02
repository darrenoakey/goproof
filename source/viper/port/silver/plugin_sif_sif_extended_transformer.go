// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2025 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/plugin/sif/SIFExtendedTransformer.scala

package silver

import (
	"fmt"
	"math/big"
	"strings"

	"gobra-direct/viper/rt"
)

///////////////////////////////////////////////////////////////////////////
// Node constructors with upstream's default metadata: X(..)() is NewX(.., NoPosition, NoInfo, NoTrafos).

func sifAnd(l, r Exp) *And         { return NewAnd(l, r, NoPosition, NoInfo, NoTrafos) }
func sifOr(l, r Exp) *Or           { return NewOr(l, r, NoPosition, NoInfo, NoTrafos) }
func sifNot(e Exp) *Not            { return NewNot(e, NoPosition, NoInfo, NoTrafos) }
func sifImplies(l, r Exp) *Implies { return NewImplies(l, r, NoPosition, NoInfo, NoTrafos) }
func sifEq(l, r Exp) *EqCmp        { return NewEqCmp(l, r, NoPosition, NoInfo, NoTrafos) }
func sifTrue() *TrueLit            { return NewTrueLit(NoPosition, NoInfo, NoTrafos) }
func sifFalse() *FalseLit          { return NewFalseLit(NoPosition, NoInfo, NoTrafos) }
func sifInhale(e Exp) *Inhale      { return NewInhale(e, NoPosition, NoInfo, NoTrafos) }
func sifAssign(v *LocalVar, e Exp) *LocalVarAssign {
	return NewLocalVarAssign(v, e, NoPosition, NoInfo, NoTrafos)
}
func sifIf(c Exp, thn, els *Seqn) *If { return NewIf(c, thn, els, NoPosition, NoInfo, NoTrafos) }
func sifSeqn(ss []Stmt, decls []Declaration) *Seqn {
	return NewSeqn(ss, decls, NoPosition, NoInfo, NoTrafos)
}
func sifLow(e Exp, pos Position, info Info, errT ErrorTrafo) *SIFLowExp {
	return NewSIFLowExp(e, rt.None[string](), rt.EmptyMap[*TypeVar, Type](), pos, info, errT)
}

// sifRenamed is `d.copy(name = name)(d.pos, d.info, d.errT)`.
func sifRenamed(d *LocalVarDecl, name string) *LocalVarDecl {
	return NewLocalVarDecl(name, d.Typ(), d.Pos(), d.Info(), d.ErrT())
}

// sifFormals gives formal arguments their upstream type Seq[LocalVarDecl].
func sifFormals(args []AnyLocalVarDecl) []*LocalVarDecl { return rt.Up[*LocalVarDecl](args) }

// sifDefined is `Seq(o1, o2, ..).flatten`.
func sifDefined(os ...rt.Option[*LocalVar]) []*LocalVar { return rt.FlattenOptions(os) }

// sifIsDomainFuncApp is the pattern `DomainFuncApp("Low", _, _)`, resp. `DomainFuncApp("LowEvent", Seq(), _)`, with the
// guard `if Config.enableNaginiSpecificFeatures`.
func sifIsDomainFuncApp(f *DomainFuncApp, name string) bool {
	return f.Funcname() == name && (name != "LowEvent" || len(f.Args()) == 0) && ConfigObj.EnableNaginiSpecificFeatures()
}

///////////////////////////////////////////////////////////////////////////
// object Config

// ConfigObjT is the object SIFExtendedTransformer.Config.
type ConfigObjT struct {
	optimizeControlFlow                     bool
	optimizeSequential                      bool
	optimizeRestrictActVars                 bool
	primedFuncAppReplacements               *rt.MutMap[string, func(*FuncApp, Exp, Exp) Exp]
	onlyTransformMethodsWithRelationalSpecs bool
	generateAllLowFuncs                     bool
	enableExperimentalFeatures              bool
	enableGotoLowEventEncoding              bool
	enableNaginiSpecificFeatures            bool
	reportError                             func(AbstractError)
	transformedProgramCallback              rt.Option[func(*Program)]
}

var ConfigObj = &ConfigObjT{
	optimizeControlFlow:       true,
	optimizeSequential:        true,
	optimizeRestrictActVars:   true,
	primedFuncAppReplacements: rt.NewMutMap[string, func(*FuncApp, Exp, Exp) Exp](),
	reportError:               func(ae AbstractError) { SIFExtendedTransformerObj.defaultReportError(ae) },
}

// OptimizeControlFlow: If true, don't generate all the control flow variables, just the ones needed for each method.
func (c *ConfigObjT) OptimizeControlFlow() bool     { return c.optimizeControlFlow }
func (c *ConfigObjT) SetOptimizeControlFlow(v bool) { c.optimizeControlFlow = v }

// OptimizeSequential: If true, try to bunch as many statements into a single if statement which was introduced for checking active
// executions, instead of having one if stmt per original statement.
func (c *ConfigObjT) OptimizeSequential() bool     { return c.optimizeSequential }
func (c *ConfigObjT) SetOptimizeSequential(v bool) { c.optimizeSequential = v }

// OptimizeRestrictActVars: If true, add an 'assume p1' at the beginning of each method, to cut down on redundant paths the
// verification could consider
func (c *ConfigObjT) OptimizeRestrictActVars() bool     { return c.optimizeRestrictActVars }
func (c *ConfigObjT) SetOptimizeRestrictActVars(v bool) { c.optimizeRestrictActVars = v }

// PrimedFuncAppReplacements: Applications of the functions which have an entry here, will be replaced by the expression
// determined by the entry in the second execution.
func (c *ConfigObjT) PrimedFuncAppReplacements() *rt.MutMap[string, func(*FuncApp, Exp, Exp) Exp] {
	return c.primedFuncAppReplacements
}
func (c *ConfigObjT) SetPrimedFuncAppReplacements(v *rt.MutMap[string, func(*FuncApp, Exp, Exp) Exp]) {
	c.primedFuncAppReplacements = v
}

// OnlyTransformMethodsWithRelationalSpecs: Set this to only transform methods that contain relational assertions somewhere in their spec or body.
// May lead to invalid programs when such a method calls another methods that does contain such specs.
func (c *ConfigObjT) OnlyTransformMethodsWithRelationalSpecs() bool {
	return c.onlyTransformMethodsWithRelationalSpecs
}
func (c *ConfigObjT) SetOnlyTransformMethodsWithRelationalSpecs(v bool) {
	c.onlyTransformMethodsWithRelationalSpecs = v
}
func (c *ConfigObjT) GenerateAllLowFuncs() bool     { return c.generateAllLowFuncs }
func (c *ConfigObjT) SetGenerateAllLowFuncs(v bool) { c.generateAllLowFuncs = v }

// EnableExperimentalFeatures: Set this to enable experimental support for certain gotos and rel-expressions.
func (c *ConfigObjT) EnableExperimentalFeatures() bool     { return c.enableExperimentalFeatures }
func (c *ConfigObjT) SetEnableExperimentalFeatures(v bool) { c.enableExperimentalFeatures = v }

// EnableGotoLowEventEncoding:
// if gotos jump backwards or outside a loop (which is not supported by the default encoding after enabling
// `enableExperimentalFeatures`), enabling this flag uses an encoding that will retain gotos but asserts that they
// are low event assuming that both executions reach the outermost context. Currently, we take a method as the
// outermost context. However, a more complete encoding could consider the outer context from the two contexts we
// are jumping from and to.
func (c *ConfigObjT) EnableGotoLowEventEncoding() bool     { return c.enableGotoLowEventEncoding }
func (c *ConfigObjT) SetEnableGotoLowEventEncoding(v bool) { c.enableGotoLowEventEncoding = v }

// EnableNaginiSpecificFeatures: If enabled, certain features specific to Nagini will be supported, e.g., the transformation of domain function
// applications and predicates with specific names
func (c *ConfigObjT) EnableNaginiSpecificFeatures() bool     { return c.enableNaginiSpecificFeatures }
func (c *ConfigObjT) SetEnableNaginiSpecificFeatures(v bool) { c.enableNaginiSpecificFeatures = v }

// ReportError is the function to be called when errors are encountered. Prints to stdout by default.
func (c *ConfigObjT) ReportError() func(AbstractError)     { return c.reportError }
func (c *ConfigObjT) SetReportError(v func(AbstractError)) { c.reportError = v }

// TransformedProgramCallback is the optional callback that is invoked after applying the SIF transformation, which can be used to print the AST for
// debugging purposes
func (c *ConfigObjT) TransformedProgramCallback() rt.Option[func(*Program)] {
	return c.transformedProgramCallback
}
func (c *ConfigObjT) SetTransformedProgramCallback(v rt.Option[func(*Program)]) {
	c.transformedProgramCallback = v
}

///////////////////////////////////////////////////////////////////////////
// object NameTransformer

// NameTransformerT is the object SIFExtendedTransformer.NameTransformer. Its outer instance is SIFExtendedTransformerObj,
// the only instance of the trait.
type NameTransformerT struct {
	usedNames *rt.MutSet[string] // names of all declarations of input program
}

var NameTransformer = &NameTransformerT{usedNames: rt.NewMutSet[string]()}

func (n *NameTransformerT) MarkUsed(names []string) { n.usedNames.AddAll(names) }

// GetUnusedName returns orig or orig_`i` s.t. result is not in usedNames.
func (n *NameTransformerT) GetUnusedName(orig string) string {
	if n.usedNames.Contains(orig) {
		index := 0
		for n.usedNames.Contains(fmt.Sprintf("%s_%d", orig, index)) {
			index += 1
		}
		result := fmt.Sprintf("%s_%d", orig, index)
		n.usedNames.Add(result)
		return result
	}
	n.usedNames.Add(orig)
	return orig
}

func (n *NameTransformerT) ClearUsedNames() { n.usedNames.Clear() }

// the following functions in the NameTransformer compute names for primed program components without depending on
// the global registry of used names:

func (*NameTransformerT) GetPrimedFieldName(f *Field) string {
	return f.Name() + "$_p" // we use '$' to avoid name clashes with user-defined fields
}

// HasPredLowFunc determines whether the predicate `p` will have a corresponding low function in the encoding.
func (*NameTransformerT) HasPredLowFunc(p *Predicate) bool {
	return p.Body().IsDefined() && SIFExtendedTransformerObj.RelationalPredicates().Contains(p)
}

// GetPredLowFuncName returns the name of the pure function for accessing a relational predicate.
func (n *NameTransformerT) GetPredLowFuncName(p *Predicate) string {
	rt.Require(n.HasPredLowFunc(p), func() string { return "only relational predicates with a body have a corresponding low pure function" })
	return n.GetPredLowFuncName2(p.Name())
}

// GetPredLowFuncName2: the function corresponding to the returned name only exists in the resulting program if the predicate has a body and is relational.
func (*NameTransformerT) GetPredLowFuncName2(predicateName string) string {
	return predicateName + "$_low" // we use '$' to avoid name clashes with user-defined functions
}
func (*NameTransformerT) IsPredLowFuncName(functionName string) bool {
	return strings.HasSuffix(functionName, "$_low")
}

// HasPredAllLowFunc determines whether the predicate `p` will have a corresponding all low function in the encoding.
func (*NameTransformerT) HasPredAllLowFunc(p *Predicate) bool {
	return p.Body().IsDefined() && ConfigObj.GenerateAllLowFuncs()
}

// GetPredAllLowFuncName returns the name of the pure function for asserting that the predicate's footprint is low.
func (n *NameTransformerT) GetPredAllLowFuncName(p *Predicate) string {
	rt.Require(n.HasPredAllLowFunc(p), func() string {
		return "predicates with a body have a corresponding all low pure function if `generateAllLowFuncs` is enabled"
	})
	return n.GetPredAllLowFuncName2(p.Name())
}
func (*NameTransformerT) GetPredAllLowFuncName2(predicateName string) string {
	return predicateName + "$_all_low" // we use '$' to avoid name clashes with user-defined functions
}
func (*NameTransformerT) IsPredAllLowFuncName(functionName string) bool {
	return strings.HasSuffix(functionName, "$_all_low")
}

///////////////////////////////////////////////////////////////////////////
// trait SIFExtendedTransformer

// SIFExtendedTransformer is the trait SIFExtendedTransformer.
type SIFExtendedTransformer interface {
	Is_SIFExtendedTransformer()
	OptimizeControlFlow(v bool)
	OptimizeSequential(v bool)
	OptimizeRestrictActVars(v bool)
	GenerateAllLowFuncs(v bool)
	OnlyTransformMethodsWithRelationalSpecs(v bool)
	ReportError(ae AbstractError)
	AddPrimedFuncAppReplacement(name string, strategy string)
	ClearPrimedFuncAppReplacement()
	PrimedNamesPerMethod() *rt.MutMap[string, rt.Map[string, string]]
	PrimedNames() *rt.MutMap[string, string]
	RelationalPredicates() *rt.MutSet[*Predicate]
	NewFields() rt.Map[string, *Field]
	SetNewFields(v rt.Map[string, *Field])
	NewPredicates() []*Predicate
	SetNewPredicates(v []*Predicate)
	Program_() *Program
	SetProgram_(v *Program)
	GetArgFunc() *DomainFunc
	SetGetArgFunc(v *DomainFunc)
	GetOldFunc() *DomainFunc
	SetGetOldFunc(v *DomainFunc)
	GetArgPFunc() *DomainFunc
	SetGetArgPFunc(v *DomainFunc)
	GetOldPFunc() *DomainFunc
	SetGetOldPFunc(v *DomainFunc)
	AllLowMethods() rt.Set[string]
	SetAllLowMethods(value rt.Set[string])
	PreservesLowMethods() rt.Set[string]
	SetPreservesLowMethods(value rt.Set[string])
	DomainFuncsToDuplicate() *rt.MutSet[*DomainFunc]
	AddDomainFuncToDuplicate(funcs ...*DomainFunc)
	Timing() bool
	SetTiming(v bool)
	Time() rt.Option[*LocalVar]
	SetTime(v rt.Option[*LocalVar])
	Skip() *Seqn
	Transform(p *Program, enableTiming bool) *Program
	CreateNewNames(p *Program)
	CollectRelationalPredicates(p *Program, relPreds *rt.MutSet[*Predicate])
	TranslateDomain(d *Domain) *Domain
	TranslateMethod(m *Method) *Method
	VarDeclsToAllLow_(in []*LocalVarDecl) Exp
	AllReachableStateLow(m *Method, old bool, predicateSrc []Exp) rt.Option[Exp]
	AllVarsAndStateLow(m *Method, vars []*LocalVarDecl, old bool, predicateSrc []Exp) Exp
	AddLownessConditions(m *Method, pres []Exp, posts []Exp) rt.Tuple2[[]Exp, []Exp]
	InferLowLoopInvariants(m *Method, preservesOnly bool) *Seqn
	IsObligationVar(v *LocalVarDecl) bool
	ObligationVars(m *Method) []string
	CreateControlFlowVars(methodBody *Seqn) *MethodControlFlowVars
	IncrementTime(p1 Exp, p2 Exp) *Seqn
	TranslateFunction(f *Function) []*Function
	TranslatePredicate(pred *Predicate) rt.Tuple2[[]*Predicate, []rt.Option[*Function]]
	TranslateStatement(s Stmt, ctx *TranslationContext) Stmt
	GetNewVar(name string, typ Type) rt.Tuple2[*LocalVarDecl, *LocalVar]
	GetNewBool(name string) rt.Tuple2[*LocalVarDecl, *LocalVar]
	IsDirectlyRelational(e Exp) bool
	IsDirectlyUnary(e Exp) bool
	IsRelational(e Exp) bool
	IsUnary(e Exp) bool
	TranslateSIFExp1(e Exp, p1 Exp, p2 Exp) Exp
	TranslateSIFExp2(e Exp, p1 Exp, p2 Exp) Exp
	TranslateSIFLowExpComparison(l *SIFLowExp, p1 Exp, p2 Exp) Exp
	TranslateAssDefault(e Exp, p1 Exp, p2 Exp) *And
	FwTs(t TransformableErrors, node ErrorNode) *Trafos
	TranslateSIFAss(e Exp, ctx *TranslationContext, relAssertCtx *TranslationContext) Exp
	TranslateToUnary(e Exp) Exp
	TranslatePredLowFuncBody(e Exp) Exp
	TranslatePredAllLowFuncBody(e Exp) Exp
	TranslatePredLowFuncOnly(e Exp, p1 Exp, p2 Exp) Exp
	TranslateResourceAccess(ra ResourceAccess) ResourceAccess
	GetPredicateLowFunction(predName string, m *Method) rt.Option[string]
	GetPredicateLowFuncExp(predName string, ctx *TranslationContext, acts rt.Option[rt.Tuple2[Exp, Exp]]) rt.Tuple2[rt.Option[string], Exp]
	SimplifyConditions(in []Exp) []Exp
	FlattenSeqn(in *Seqn) *Seqn
	BigAnd(it []Exp, pos Position, info Info, errT ErrorTrafo) Exp
}

// SIFExtendedTransformerBase holds the state and the concrete members of the trait.
type SIFExtendedTransformerBase struct {
	rt.SelfHolder
	primedNamesPerMethod    *rt.MutMap[string, rt.Map[string, string]]
	primedNames             *rt.MutMap[string, string]
	relationalPredicates    *rt.MutSet[*Predicate]
	newFields               rt.Map[string, *Field]
	newPredicates           []*Predicate
	program_                *Program
	getArgFunc              *DomainFunc
	getOldFunc              *DomainFunc
	getArgPFunc             *DomainFunc
	getOldPFunc             *DomainFunc
	allLowMethods_          rt.Set[string]
	preservesLowMethods_    rt.Set[string]
	domainFuncsToDuplicate_ *rt.MutSet[*DomainFunc]
	timing                  bool
	time                    rt.Option[*LocalVar]
	skip                    *Seqn
}

// SIFExtendedTransformerObjT is the object SIFExtendedTransformer extends SIFExtendedTransformer.
type SIFExtendedTransformerObjT struct{ SIFExtendedTransformerBase }

var SIFExtendedTransformerObj = newSIFExtendedTransformerObjT()

func newSIFExtendedTransformerObjT() *SIFExtendedTransformerObjT {
	x := &SIFExtendedTransformerObjT{}
	x.InitSelf(x)
	x.InitSIFExtendedTransformer()
	return x
}

// InitSIFExtendedTransformer runs the body of the trait.
func (x *SIFExtendedTransformerBase) InitSIFExtendedTransformer() {
	x.primedNamesPerMethod = rt.NewMutMap[string, rt.Map[string, string]]()
	x.primedNames = rt.NewMutMap[string, string]()
	x.relationalPredicates = rt.NewMutSet[*Predicate]()
	x.domainFuncsToDuplicate_ = rt.NewMutSet[*DomainFunc]()
	x.skip = sifSeqn(nil, nil)
}

func (*SIFExtendedTransformerBase) Is_SIFExtendedTransformer() {}

// me is `this`: overridable members are called through it.
func (x *SIFExtendedTransformerBase) me() SIFExtendedTransformer {
	return x.Self().(SIFExtendedTransformer)
}

func (x *SIFExtendedTransformerBase) OptimizeControlFlow(v bool) {
	ConfigObj.SetOptimizeControlFlow(v)
}
func (x *SIFExtendedTransformerBase) OptimizeSequential(v bool) { ConfigObj.SetOptimizeSequential(v) }
func (x *SIFExtendedTransformerBase) OptimizeRestrictActVars(v bool) {
	ConfigObj.SetOptimizeRestrictActVars(v)
}
func (x *SIFExtendedTransformerBase) GenerateAllLowFuncs(v bool) {
	ConfigObj.SetGenerateAllLowFuncs(v)
}
func (x *SIFExtendedTransformerBase) OnlyTransformMethodsWithRelationalSpecs(v bool) {
	ConfigObj.SetOnlyTransformMethodsWithRelationalSpecs(v)
}

func (x *SIFExtendedTransformerBase) ReportError(ae AbstractError) { ConfigObj.ReportError()(ae) }

// AddPrimedFuncAppReplacement:
//
//	define FR
//
//	FR[f(e...)] -> P[e1] if strategy is first_arg
//	FR[f(e...)] -> true if strategy is true
func (x *SIFExtendedTransformerBase) AddPrimedFuncAppReplacement(name string, strategy string) {
	switch strategy {
	case "first_arg":
		ConfigObj.PrimedFuncAppReplacements().Put(name, func(fn *FuncApp, p1, p2 Exp) Exp {
			return SIFExtendedTransformer_TranslatePrime(x.me(), rt.Head(fn.Args()), p1, p2)
		})
	case "true":
		ConfigObj.PrimedFuncAppReplacements().Put(name, func(fn *FuncApp, _, _ Exp) Exp {
			return NewTrueLit(fn.Pos(), fn.Info(), fn.ErrT())
		})
	default:
		// Upstream creates this exception but does not throw it.
		_ = rt.NewIllegalArgumentException(fmt.Sprintf("Unknown strategy \"%s\" for primed function application replacement.", strategy))
	}
}
func (x *SIFExtendedTransformerBase) ClearPrimedFuncAppReplacement() {
	ConfigObj.PrimedFuncAppReplacements().Clear()
}

func (x *SIFExtendedTransformerBase) PrimedNamesPerMethod() *rt.MutMap[string, rt.Map[string, string]] {
	return x.primedNamesPerMethod
}
func (x *SIFExtendedTransformerBase) PrimedNames() *rt.MutMap[string, string] { return x.primedNames }
func (x *SIFExtendedTransformerBase) RelationalPredicates() *rt.MutSet[*Predicate] {
	return x.relationalPredicates
}

// NewFields maps field name of first execution to second execution's field. Note that the first execution's fields are not in
// this map, i.e., this map's values correspond only to half of the product program's fields.
func (x *SIFExtendedTransformerBase) NewFields() rt.Map[string, *Field]     { return x.newFields }
func (x *SIFExtendedTransformerBase) SetNewFields(v rt.Map[string, *Field]) { x.newFields = v }
func (x *SIFExtendedTransformerBase) NewPredicates() []*Predicate           { return x.newPredicates }
func (x *SIFExtendedTransformerBase) SetNewPredicates(v []*Predicate)       { x.newPredicates = v }
func (x *SIFExtendedTransformerBase) Program_() *Program                    { return x.program_ }
func (x *SIFExtendedTransformerBase) SetProgram_(v *Program)                { x.program_ = v }
func (x *SIFExtendedTransformerBase) GetArgFunc() *DomainFunc               { return x.getArgFunc }
func (x *SIFExtendedTransformerBase) SetGetArgFunc(v *DomainFunc)           { x.getArgFunc = v }
func (x *SIFExtendedTransformerBase) GetOldFunc() *DomainFunc               { return x.getOldFunc }
func (x *SIFExtendedTransformerBase) SetGetOldFunc(v *DomainFunc)           { x.getOldFunc = v }
func (x *SIFExtendedTransformerBase) GetArgPFunc() *DomainFunc              { return x.getArgPFunc }
func (x *SIFExtendedTransformerBase) SetGetArgPFunc(v *DomainFunc)          { x.getArgPFunc = v }
func (x *SIFExtendedTransformerBase) GetOldPFunc() *DomainFunc              { return x.getOldPFunc }
func (x *SIFExtendedTransformerBase) SetGetOldPFunc(v *DomainFunc)          { x.getOldPFunc = v }

func (x *SIFExtendedTransformerBase) AllLowMethods() rt.Set[string]         { return x.allLowMethods_ }
func (x *SIFExtendedTransformerBase) SetAllLowMethods(value rt.Set[string]) { x.allLowMethods_ = value }

// PreservesLowMethods: all methods that are known to preserve
func (x *SIFExtendedTransformerBase) PreservesLowMethods() rt.Set[string] {
	return x.preservesLowMethods_
}
func (x *SIFExtendedTransformerBase) SetPreservesLowMethods(value rt.Set[string]) {
	x.preservesLowMethods_ = value
}

func (x *SIFExtendedTransformerBase) DomainFuncsToDuplicate() *rt.MutSet[*DomainFunc] {
	return x.domainFuncsToDuplicate_
}
func (x *SIFExtendedTransformerBase) AddDomainFuncToDuplicate(funcs ...*DomainFunc) {
	x.domainFuncsToDuplicate_.AddAll(funcs)
}

func (x *SIFExtendedTransformerBase) Timing() bool                   { return x.timing }
func (x *SIFExtendedTransformerBase) SetTiming(v bool)               { x.timing = v }
func (x *SIFExtendedTransformerBase) Time() rt.Option[*LocalVar]     { return x.time }
func (x *SIFExtendedTransformerBase) SetTime(v rt.Option[*LocalVar]) { x.time = v }
func (x *SIFExtendedTransformerBase) Skip() *Seqn                    { return x.skip }

func (x *SIFExtendedTransformerBase) defaultReportError(ae AbstractError) {
	panic(rt.NewRuntimeException(rt.Str(ae)))
}

func (x *SIFExtendedTransformerBase) Transform(p *Program, enableTiming bool) *Program {
	t := x.me()
	t.PrimedNames().Clear()
	NameTransformer.ClearUsedNames()
	t.SetNewFields(rt.EmptyMap[string, *Field]())
	t.SetNewPredicates(nil)
	t.SetTiming(enableTiming)
	t.SetProgram_(p)

	// pre-fill `usedNames` with all declarations present in `p`, s.t., invocations of `getUnusedName` actually return
	// fresh names:
	allNames := rt.Collect(p.Iterator(), func(n Node) (string, bool) {
		if d, ok := n.(Declaration); ok {
			return d.Name(), true
		}
		return "", false
	})
	NameTransformer.MarkUsed(allNames)

	t.CollectRelationalPredicates(t.Program_(), t.RelationalPredicates()) // add all relational predicates
	t.CreateNewNames(p)
	t.SetNewFields(rt.MapFromSeq(rt.Map1(p.Fields(), func(f *Field) rt.Tuple2[string, *Field] {
		return rt.T2(f.Name(), NewField(t.PrimedNames().Apply(f.Name()), f.Typ(), f.Pos(), f.Info(), f.ErrT()))
	})))
	productFields := rt.Concat(p.Fields(), t.NewFields().Values())

	for _, fn := range p.Functions() {
		parts := rt.Concat(fn.Pres(), fn.Posts(), fn.Body().ToSeq())
		for _, part := range parts {
			if t.IsRelational(part) {
				t.ReportError(NewInternal(part, NewFeatureUnsupported(part, "Relational assertions are not allowed in functions."), false))
			}
		}
	}

	newFunctions := rt.FlatMap(p.Functions(), t.TranslateFunction)
	t.SetNewPredicates(nil)
	for _, pred := range p.Predicates() {
		r := t.TranslatePredicate(pred)
		newPs, predFuncs := r.F1, r.F2
		t.SetNewPredicates(rt.Concat(t.NewPredicates(), newPs))
		newFunctions = rt.Concat(newFunctions, rt.FlattenOptions(predFuncs))
	}
	newDomains := rt.Map1(p.Domains(), t.TranslateDomain)

	var newMethods []*Method
	if ConfigObj.OnlyTransformMethodsWithRelationalSpecs() {
		relationalMethods := rt.Filter(p.Methods(), func(m *Method) bool {
			return Node_ExistsDefined(m, func(n Node) (bool, bool) {
				e, ok := n.(Exp)
				return true, ok && !t.IsDirectlyUnary(e)
			})
		})
		unaryMethods := rt.Filter(p.Methods(), func(m *Method) bool { return !rt.Contains(relationalMethods, m) })
		newMethods = rt.Concat(rt.Map1(relationalMethods, t.TranslateMethod), unaryMethods)
	} else {
		newMethods = rt.Map1(p.Methods(), t.TranslateMethod)
	}

	res := NewProgram(newDomains, productFields, newFunctions, t.NewPredicates(), newMethods, p.Extensions(), p.Pos(), p.Info(), p.ErrT())
	if ConfigObj.TransformedProgramCallback().IsDefined() {
		ConfigObj.TransformedProgramCallback().Get()(res)
	}
	return res
}

// TODO REM: depends on the results of relationalPredicates

// CreateNewNames creates the new names for the programs variables, heap-dependent functions,
// and predicates, which are used for the second execution. Updates primedNames.
// p is the program being encoded.
func (x *SIFExtendedTransformerBase) CreateNewNames(p *Program) {
	t := x.me()
	// duplicate domain func names where needed
	for _, df := range t.DomainFuncsToDuplicate().ToSeq() { // TODO REM: currently, domainFuncsToDuplicate is empty
		t.PrimedNames().Put(df.Name(), NameTransformer.GetUnusedName(df.Name()))
	}
	// duplicate field names
	for _, f := range p.Fields() {
		t.PrimedNames().Put(f.Name(), NameTransformer.GetPrimedFieldName(f))
	}
	// duplicate names for functions which depend on the heap
	for _, f := range p.Functions() {
		if x.isHeapDependent(f, p) {
			t.PrimedNames().Put(f.Name(), NameTransformer.GetUnusedName(f.Name()))
		}
	}
	// duplicate names for predicates
	for _, pred := range p.Predicates() {
		t.PrimedNames().Put(pred.Name(), NameTransformer.GetUnusedName(pred.Name())) // new predicate name
	}
}

func (x *SIFExtendedTransformerBase) isHeapDependent(f *Function, p *Program) bool {
	return rt.Exists(f.Pres(), func(pre Exp) bool { return pre.IsHeapDependent(p) })
}

// CollectRelationalPredicates adds to `relPreds` all predicates in `p` that have to be relational.
func (x *SIFExtendedTransformerBase) CollectRelationalPredicates(p *Program, relPreds *rt.MutSet[*Predicate]) {
	t := x.me()
	// Returns whether pred has low expression
	directlyRelational := func(pred *Predicate) bool {
		return pred.Body().IsDefined() && !t.IsDirectlyUnary(pred.Body().Get())
	}

	relPreds.Clear()
	relPreds.AddAll(rt.Filter(p.Predicates(), directlyRelational))

	// Add all predicates to relPreds who are a dependency of a predicate in relPreds (in either direction)

	dependencies := rt.NewMutMap[string, rt.Set[string]]()
	revDependencies := rt.NewMutMap[string, rt.Set[string]]()
	add := func(m *rt.MutMap[string, rt.Set[string]], key string, name string) {
		m.Put(key, m.GetOrElse(key, func() rt.Set[string] { return rt.SetOf[string]() }).PlusAll([]string{name}))
	}

	for _, pred := range p.Predicates() {
		// put the name of this as depending on all referenced predicates
		if pred.Body().IsEmpty() {
			continue
		}
		for _, pap := range rt.Collect(pred.Body().Get().Iterator(), func(n Node) (*PredicateAccessPredicate, bool) {
			pap, ok := n.(*PredicateAccessPredicate)
			return pap, ok
		}) {
			loc := pap.Loc().(*PredicateAccess)
			add(dependencies, loc.PredicateName(), pred.Name())
			add(revDependencies, pred.Name(), loc.PredicateName())
		}
	}

	// go through dependent predicates to add them to relationals
	queue := rt.NewBuffer(rt.Map1(relPreds.ToSeq(), func(rp *Predicate) string { return rp.Name() })...)
	for queue.NonEmpty() {
		head := queue.Dequeue()
		for _, m := range []*rt.MutMap[string, rt.Set[string]]{dependencies, revDependencies} {
			for _, dep := range m.GetOrElse(head, func() rt.Set[string] { return rt.SetOf[string]() }).ToSeq() {
				if relPreds.Add(p.FindPredicate(dep)) {
					queue.Append(dep)
				}
			}
		}
	}
}

func (x *SIFExtendedTransformerBase) TranslateDomain(d *Domain) *Domain {
	t := x.me()
	newFunctions := rt.FlatMap(d.Functions(), func(df *DomainFunc) []*DomainFunc {
		if t.DomainFuncsToDuplicate().Contains(df) {
			return []*DomainFunc{df, NewDomainFunc(t.PrimedNames().Apply(df.Name()), df.FormalArgs(), df.Typ(), df.Unique(), df.Interpretation(), df.Pos(), df.Info(), df.DomainName(), df.ErrT())}
		}
		return []*DomainFunc{df}
	})
	for _, ax := range d.Axioms() {
		if t.IsRelational(ax.Exp()) {
			t.ReportError(NewInternal(ax.Exp(), NewFeatureUnsupported(ax.Exp(), "Relational assertions are not allowed in domains."), false))
		}
	}
	return NewDomain(d.Name(), newFunctions, d.Axioms(), d.TypVars(), d.Interpretations(), d.Pos(), d.Info(), d.ErrT())
}

// lastTerminates is `var terminates = None; es.foreach(e => e.visit { case t: SIFTerminatesExp => terminates = Some(t) })`.
func (x *SIFExtendedTransformerBase) lastTerminates(es []Exp) rt.Option[*SIFTerminatesExp] {
	terminates := rt.None[*SIFTerminatesExp]()
	for _, e := range es {
		Node_Visit(e, func(n Node) (struct{}, bool) {
			t, ok := n.(*SIFTerminatesExp)
			if ok {
				terminates = rt.Some(t)
			}
			return struct{}{}, ok
		})
	}
	return terminates
}

// TranslateMethod:
//
//	define Method
//
//	Method[
//	   method M(x...) returns (r...)
//	     requires P
//	     ensures Q
//	   { s }
//	] ->
//
//	method M(p1,p2,t1,t2,x...,x'...) returns (t1_,t2_,r...,r'...)
//	  requires Assertion[P]
//	  requires Assertion[AllVarsAndStateLow[P] ]                                    // if `M` is in allLowMethods
//	  requires Assertion[!TERMINATION ==> low_event] && Assertion[low(TERMINATION)] // if SIFTerminatesExp exists in precondition P
//	  ensures  Assertion[Q]
//	  ensures  Assertion[AllVarsAndStateLow[Q] ]                                // if `M` is in allLowMethods
//	  ensures  Assertion[AllVarsAndStateLow[old(P)] ==> AllVarsAndStateLow[Q] ] // if `M` is in preservesLowMethods
//	  ensures  old(TERMINATION) // if SIFTerminatesExp exists in precondition P
//	  ensures  !p1 ==> t1 == t1_ // if timing if active
//	  ensures  !p2 ==> t2 == t2_ // if timing if active
//	{
//	   assume p1
//	   t1_ := t1; t2_ := t2;
//	   createControlFlowVars(z)
//	   Statement[z]
//	}
//
//	  where z is inferLowLoopInvariants(s) if M is all low or preserves low and otherwise, s.
func (x *SIFExtendedTransformerBase) TranslateMethod(m *Method) *Method {
	t := x.me()
	primedBefore := t.PrimedNames().Clone() // to restore primed names
	p1d, p1r := x.newBool("p1")
	p2d, p2r := x.newBool("p2")
	toAdd := []*LocalVarDecl{p1d, p2d}
	t1d, t1r := x.newVar("t1", Int)
	t2d, t2r := x.newVar("t2", Int)
	if t.Timing() {
		toAdd = []*LocalVarDecl{p1d, p2d, t1d, t2d}
		t.PrimedNames().Put(t1d.Name(), t2d.Name())
		t.SetTime(rt.Some(t1r))
	}

	// duplicated is flatMap { a => Seq(a, primed a) } with registration of the primed name.
	duplicated := func(decls []*LocalVarDecl) []*LocalVarDecl {
		return rt.FlatMap(decls, func(a *LocalVarDecl) []*LocalVarDecl {
			newName := NameTransformer.GetUnusedName(a.Name())
			t.PrimedNames().Put(a.Name(), newName)
			return []*LocalVarDecl{a, sifRenamed(a, newName)}
		})
	}
	newArgs := rt.Concat(toAdd, duplicated(sifFormals(m.FormalArgs())))
	var toAddRet []*LocalVarDecl
	t1dr, t1rr := x.newVar("t1", Int)
	t2dr, t2rr := x.newVar("t2", Int)
	if t.Timing() {
		toAddRet = []*LocalVarDecl{t1dr, t2dr}
		t.PrimedNames().Put(t1dr.Name(), t2dr.Name())
		t.SetTime(rt.Some(t1rr))
	}
	newReturns := rt.Concat(toAddRet, duplicated(m.FormalReturns()))

	lowness := t.AddLownessConditions(m, m.Pres(), m.Posts()) // adds AllVarsAndStateLow to pre and post
	outermost := rt.T2[Exp, Exp](p1r, p2r)
	condCtx := NewTranslationContext(p1r, p2r, EmptyControlFlowVars.Apply(), m, outermost, false)
	preCtx := NewTranslationContext(p1r, p2r, condCtx.CtrlVars(), m, outermost, true)
	newPres := rt.Map1(lowness.F1, func(e Exp) Exp { return t.TranslateSIFAss(e, preCtx, nil) })
	newPosts := rt.Map1(lowness.F2, func(e Exp) Exp { return t.TranslateSIFAss(e, condCtx, nil) })
	// Termination channels
	terminates := x.lastTerminates(m.Pres())
	if terminates.IsDefined() {
		newPres = t.SimplifyConditions(rt.Concat(newPres, x.terminationChannelsLowChecks(terminates.Get(), condCtx)))
		cond := terminates.Get().Cond()
		notTight := NewErrTrafo(func(AbstractVerificationError) (AbstractVerificationError, bool) {
			return NewSIFTerminationChannelCheckFailed(cond, NewSIFTermCondNotTight(terminates.Get()), false), true
		})
		newPosts = rt.Append(newPosts, t.TranslateSIFAss(NewOld(cond, cond.Pos(), cond.Info(), MakeTrafoPair.Apply(notTight, cond.ErrT())), condCtx, nil))
	}

	if t.Timing() {
		timeUnchanged1 := sifImplies(sifNot(p1r), sifEq(t1r, t1rr))
		timeUnchanged2 := sifImplies(sifNot(p2r), sifEq(t2r, t2rr))
		newPosts = rt.Append[Exp](newPosts, timeUnchanged1, timeUnchanged2)
	}

	var firstStatements []Stmt
	if ConfigObj.OptimizeRestrictActVars() {
		firstStatements = append(firstStatements, sifInhale(p1r))
	}
	if t.Timing() {
		firstStatements = append(firstStatements, sifAssign(t1rr, t1r), sifAssign(t2rr, t2r))
		t.SetTime(rt.Some(t1rr))
	}

	newBody := rt.None[*Seqn]()
	if m.Body().IsDefined() {
		body := m.Body().Get()
		if t.AllLowMethods().Contains(m.Name()) || t.PreservesLowMethods().Contains(m.Name()) {
			body = t.InferLowLoopInvariants(m, t.PreservesLowMethods().Contains(m.Name()))
		}

		// find which control variables the method requires
		ctrlVars := t.CreateControlFlowVars(body)
		ctx := NewTranslationContext(p1r, p2r, ctrlVars, m, outermost, false)

		stmts := rt.Concat(firstStatements, ctrlVars.InitAssigns(), []Stmt{t.TranslateStatement(body, ctx).(*Seqn)})
		newBody = rt.Some(sifSeqn(stmts, rt.Up[Declaration](ctrlVars.Declarations())))
	}

	t.SetTime(rt.None[*LocalVar]())
	t.PrimedNamesPerMethod().Put(m.Name(), t.PrimedNames().ToMap())
	t.PrimedNames().Clear()
	t.PrimedNames().PutAll(primedBefore.Entries())
	return NewMethod(m.Name(), newArgs, newReturns, newPres, newPosts, newBody, m.Pos(), m.Info(), m.ErrT())
}

// VarDeclsToAllLow_ takes a sequence of LocalVarDecls and produces an expression saying each pair of adjacent variables are equal.
//
//	define AllLowVar
//
//	AllLowVar[x1,...,xN] = low(x1) && ... && low(xN)
func (x *SIFExtendedTransformerBase) VarDeclsToAllLow_(in []*LocalVarDecl) Exp {
	lows := rt.Map1(in, func(decl *LocalVarDecl) Exp { return sifLow(decl.LocalVar(), NoPosition, NoInfo, NoTrafos) })
	return rt.ReduceRight(lows, func(v, e Exp) Exp { return sifAnd(v, e) })
}

// AllReachableStateLow:
//
//	define AllReachableStateLow
//
//	AllReachableStateLow[acc(x.f,a)] -> low(x.f)
//	AllReachableStateLow[acc(p(e...),a)] -> p_all_low()
//	AllReachableStateLow[old(P)] -> old(AllReachableStateLow[P])
//
//	AllReachableStateLow[C(e1,e2)] -> AllReachableStateLow[e1] && AllReachableStateLow[e2] where C does not contain a permission
func (x *SIFExtendedTransformerBase) AllReachableStateLow(m *Method, old bool, predicateSrc []Exp) rt.Option[Exp] {
	t := x.me()
	var lowExpressions []Exp

	// all accs to fields in preconditions
	allFieldAccesses := rt.Distinct(rt.FlatMap(m.Pres(), func(e Exp) []*FieldAccess {
		return Node_DeepCollect(e, func(n Node) (*FieldAccess, bool) {
			if fap, ok := n.(*FieldAccessPredicate); ok {
				return fap.Loc().(*FieldAccess), true
			}
			return nil, false
		})
	}))
	for _, fieldAcc := range allFieldAccesses {
		eq := sifLow(fieldAcc, m.Pos(), m.Info(), m.ErrT()) // TODO REM: translate result. Currently, for predicates, the result is translated, but not for fields, which is not symmetric.
		if old {
			lowExpressions = append(lowExpressions, NewOld(eq, m.Pos(), m.Info(), m.ErrT()))
		} else {
			lowExpressions = append(lowExpressions, eq)
		}
	}

	// all accs we get via predicates
	lowExpressions = append(lowExpressions, rt.FlatMap(predicateSrc, func(e Exp) []Exp {
		return Node_DeepCollect(e, func(n Node) (Exp, bool) {
			p, ok := n.(*PredicateAccessPredicate)
			if !ok {
				return nil, false
			}
			loc := p.Loc().(*PredicateAccess)
			funcApp := NewFuncApp(NameTransformer.GetPredAllLowFuncName2(loc.PredicateName()), sifBothArgs(t, loc, nil, nil), p.Pos(), p.Info(), Bool, p.ErrT())
			if old {
				return NewOld(funcApp, m.Pos(), m.Info(), m.ErrT()), true
			}
			return funcApp, true
		})
	})...)

	if len(lowExpressions) > 0 {
		return rt.Some(rt.ReduceRight(lowExpressions, func(a, b Exp) Exp { return NewAnd(a, b, m.Pos(), m.Info(), m.ErrT()) }))
	}
	return rt.None[Exp]()
}

// sifPrimed is `es.map(a => translatePrime(a, p1, p2))`.
func sifPrimed(t SIFExtendedTransformer, es []Exp, p1, p2 Exp) []Exp {
	return rt.Map1(es, func(a Exp) Exp { return SIFExtendedTransformer_TranslatePrime(t, a, p1, p2) })
}

// sifBothArgs is `loc.args ++ loc.args.map(a => translatePrime(a, p1, p2))`.
func sifBothArgs(t SIFExtendedTransformer, loc *PredicateAccess, p1, p2 Exp) []Exp {
	return rt.Concat(loc.Args(), sifPrimed(t, loc.Args(), p1, p2))
}

// AllVarsAndStateLow:
//
//	define AllVarsAndStateLow
//
//	AllVarsAndStateLow[P,x1,...,xN] -> low(y1) && ... && low(yN) && AllReachableStateLow[P]
//
//	where y... are x... without obligation variables
func (x *SIFExtendedTransformerBase) AllVarsAndStateLow(m *Method, vars []*LocalVarDecl, old bool, predicateSrc []Exp) Exp {
	t := x.me()
	nonObligationVars := rt.FilterNot(vars, t.IsObligationVar)
	allArgsLow := rt.None[Exp]()
	if len(nonObligationVars) > 0 {
		allArgsLow = rt.Some(t.VarDeclsToAllLow_(nonObligationVars))
	}
	allStateLow := t.AllReachableStateLow(m, old, predicateSrc)
	return t.BigAnd(rt.FlattenOptions([]rt.Option[Exp]{allArgsLow, allStateLow}), m.Pos(), m.Info(), m.ErrT())
}

// AddLownessConditions:
//
//	define Lowness
//
//	Lowness[P,Q] =
//	  (
//	    P
//	    && AllVarsAndStateLow[P], // if `m` is in allLowMethods
//	    Q
//	    && AllVarsAndStateLow[Q] // if `m` is in allLowMethods
//	    && AllVarsAndStateLow[old(P)] ==> AllVarsAndStateLow[Q] // if `m` is in preservesLowMethods
//	  )
func (x *SIFExtendedTransformerBase) AddLownessConditions(m *Method, pres []Exp, posts []Exp) rt.Tuple2[[]Exp, []Exp] {
	t := x.me()
	formalArgs := sifFormals(m.FormalArgs())
	newPres := pres
	if t.AllLowMethods().Contains(m.Name()) {
		newPres = rt.Append(newPres, t.AllVarsAndStateLow(m, formalArgs, false, m.Pres()))
	}
	newPosts := posts
	if t.AllLowMethods().Contains(m.Name()) {
		newPosts = rt.Append(newPosts, t.AllVarsAndStateLow(m, m.FormalReturns(), false, m.Posts()))
	}
	if t.PreservesLowMethods().Contains(m.Name()) {
		newPosts = rt.Append[Exp](newPosts, NewImplies(
			t.AllVarsAndStateLow(m, formalArgs, true, m.Pres()),
			t.AllVarsAndStateLow(m, m.FormalReturns(), false, m.Posts()), m.Pos(), m.Info(), m.ErrT()))
	}
	return rt.T2(newPres, newPosts)
}

func (x *SIFExtendedTransformerBase) InferLowLoopInvariants(m *Method, preservesOnly bool) *Seqn {
	t := x.me()
	_obligationVars := t.ObligationVars(m)
	return m.Body().Get().Transform(func(n Node) (Node, bool) {
		w, ok := n.(*While)
		if !ok {
			return nil, false
		}
		targets := rt.FilterNot(rt.Distinct(rt.Flatten(Node_DeepCollect(w, func(n Node) ([]*LocalVar, bool) {
			switch s := n.(type) {
			case *LocalVarAssign:
				return []*LocalVar{s.Lhs().(*LocalVar)}, true
			case *MethodCall:
				return s.Targets(), true
			case *NewStmt:
				return []*LocalVar{s.Lhs()}, true
			}
			return nil, false
		}))), func(v *LocalVar) bool { return rt.Contains(_obligationVars, v.Name()) })
		additionalInvs := rt.Concat(
			rt.Map1(targets, func(lv *LocalVar) Exp { return sifLow(lv, NoPosition, NoInfo, NoTrafos) }),
			t.AllReachableStateLow(m, false, m.Pres()).ToSeq())
		if preservesOnly {
			additionalInvs = rt.Map1(additionalInvs, func(i Exp) Exp {
				return sifImplies(t.AllVarsAndStateLow(m, sifFormals(m.FormalArgs()), true, m.Pres()), i)
			})
		}
		newInvs := rt.Concat(w.Invs(), additionalInvs)
		return NewWhile(w.Cond(), newInvs, w.Body(), w.Pos(), w.Info(), w.ErrT()), true
	}, Traverse.Innermost()).(*Seqn)
}

// IsObligationVar returns whether a variable was marked as an obligation.
func (x *SIFExtendedTransformerBase) IsObligationVar(v *LocalVarDecl) bool {
	vi := Info_GetUniqueInfo[*SIFInfo](v.Info())
	return vi.IsDefined() && vi.Get().ObligationVar()
}

func (x *SIFExtendedTransformerBase) ObligationVars(m *Method) []string {
	t := x.me()
	return Node_DeepCollect(m, func(n Node) (string, bool) {
		if d, ok := n.(*LocalVarDecl); ok && t.IsObligationVar(d) {
			return d.Name(), true
		}
		return "", false
	})
}

// CreateControlFlowVars identifies all targets of gotos and whether returns,breaks, continsues, raises, and try catch exists
// and returns the corresponding control flow context.
func (x *SIFExtendedTransformerBase) CreateControlFlowVars(methodBody *Seqn) *MethodControlFlowVars {
	nodes := methodBody.Iterator()
	gotos := rt.SetFromSeq(rt.Collect(nodes, func(n Node) (string, bool) {
		if g, ok := n.(*Goto); ok {
			return g.Target(), true
		}
		return "", false
	}))
	labels := rt.SetFromSeq(rt.Collect(nodes, func(n Node) (*Label, bool) { // targets of gotos
		l, ok := n.(*Label)
		return l, ok && gotos.Contains(l.Name())
	}))
	if !ConfigObj.OptimizeControlFlow() {
		return NewMethodControlFlowVars(true, true, true, true, labels)
	}
	hasRet, hasBreak, hasCont, hasExcept := false, false, false, false
	Node_Visit(methodBody, func(n Node) (struct{}, bool) {
		switch n.(type) {
		case *SIFReturnStmt:
			hasRet = true
		case *SIFBreakStmt:
			hasBreak = true
		case *SIFContinueStmt:
			hasCont = true
		case *SIFRaiseStmt, *SIFTryCatchStmt:
			hasExcept = true
		default:
			return struct{}{}, false
		}
		return struct{}{}, true
	})
	if labels.NonEmpty() && (hasRet || hasBreak || hasCont || hasExcept) {
		panic(rt.NewIllegalArgumentException(""))
	}
	return NewMethodControlFlowVars(hasRet, hasBreak, hasCont, hasExcept, labels)
}

// IncrementTime:
//
//	if p1 { time1 += 1 }; if p2 { time2 += 1 } // if timing is active
//	skip                                       // otherhwise
func (x *SIFExtendedTransformerBase) IncrementTime(p1 Exp, p2 Exp) *Seqn {
	t := x.me()
	if t.Timing() {
		time := t.Time().Get()
		inc := NewAdd(time, NewIntLit(big.NewInt(1), NoPosition, NoInfo, NoTrafos), NoPosition, NoInfo, NoTrafos)
		timeInc1 := sifIf(p1, sifSeqn([]Stmt{sifAssign(time, inc)}, nil), t.Skip())
		timeInc2 := sifIf(p2, sifSeqn([]Stmt{sifAssign(SIFExtendedTransformer_TranslatePrime(t, time, p1, p2), SIFExtendedTransformer_TranslatePrime[Exp](t, inc, p1, p2))}, nil), t.Skip())
		return sifSeqn([]Stmt{timeInc1, timeInc2}, nil)
	}
	return t.Skip()
}

// terminationChannelsLowChecks:
//
//	define TerminationChannelsLowChecks
//
//	TerminationChannelsLowChecks[P] -> Assertion[!P ==> low_event] && Assertion[low(P)]
func (x *SIFExtendedTransformerBase) terminationChannelsLowChecks(terminates *SIFTerminatesExp, ctx *TranslationContext) []Exp {
	t := x.me()
	trafoPair := func(reason func() ErrorReason) ErrorTrafo {
		trafo := NewErrTrafo(func(AbstractVerificationError) (AbstractVerificationError, bool) {
			return NewSIFTerminationChannelCheckFailed(terminates, reason(), false), true
		}).Plus(NewReTrafo(func(ErrorReason) (ErrorReason, bool) { return reason(), true }))
		return MakeTrafoPair.Apply(trafo, terminates.ErrT())
	}
	pos := terminates.Pos()
	info := terminates.Info()
	condLowEventReasonPair := trafoPair(func() ErrorReason { return NewSIFTermCondLowEvent(terminates) })
	condLowReasonPair := trafoPair(func() ErrorReason { return NewSIFTermCondNotLow(terminates) })
	// Note: cast here is not very elegant, maybe there's a better way to attach the error reason
	// to result of translateSIFAss
	lowEvent := t.TranslateSIFAss(NewImplies(NewNot(terminates.Cond(), pos, info, condLowEventReasonPair),
		NewSIFLowEventExp(pos, info, condLowEventReasonPair), pos, info, condLowEventReasonPair), ctx, nil).(*Implies)
	low := t.TranslateSIFAss(sifLow(terminates.Cond(), pos, info, condLowReasonPair), ctx, nil).(*Implies)
	return []Exp{
		NewImplies(lowEvent.Left(), lowEvent.Right(), pos, info, condLowEventReasonPair),
		NewImplies(low.Left(), low.Right(), pos, info, condLowReasonPair),
	}
}

// TranslateFunction translates a function into MPP. Create two versions (one per execution) if it is heap dependent.
// The result is a list of either the original function or the two versions.
func (x *SIFExtendedTransformerBase) TranslateFunction(f *Function) []*Function {
	t := x.me()
	if !t.PrimedNames().Contains(f.Name()) {
		return []*Function{f}
	}

	// create one function for each execution using different field versions
	normal := func(e Exp) Exp { return SIFExtendedTransformer_TranslateNormal(t, e, nil, nil) }
	prime := func(e Exp) Exp { return SIFExtendedTransformer_TranslatePrime(t, e, nil, nil) }
	newPres1 := rt.Map1(f.Pres(), normal)
	newPres2 := rt.Map1(f.Pres(), prime)
	newPosts1 := rt.Map1(f.Posts(), normal)
	newPosts2 := rt.Map1(f.Posts(), prime)

	newBody1 := f.Body().Map(normal)
	newBody2 := f.Body().Map(prime)

	args := sifFormals(f.FormalArgs())
	// func f(x...): T requires N[P] ensures N[Q] { N[e] }
	f1 := NewFunction(f.Name(), args, f.Typ(), newPres1, newPosts1, newBody1, f.Pos(), f.Info(), f.ErrT())
	// func f'(x...): T requires P[P] ensures P[Q] { P[e] }
	f2 := NewFunction(t.PrimedNames().Apply(f.Name()), args, f.Typ(), newPres2, newPosts2, newBody2, f.Pos(), f.Info(), f.ErrT())
	return []*Function{f1, f2}
}

// TranslatePredicate translates a predicate into MPP. Creates two copies of the predicate: one version for first execution,
// one for the second. The predicates only contain the unary expressions of the original predicate.
// Generates a function containing all the relational expressions in the predicates body.
// The result is the list of the new predicates, plus the low-function.
func (x *SIFExtendedTransformerBase) TranslatePredicate(pred *Predicate) rt.Tuple2[[]*Predicate, []rt.Option[*Function]] {
	t := x.me()
	// since we translate the body to normal and prime, we also translate the predicate's parameters
	// LA 4.7.25: as we do not register the primed version of the predicate's parameters, `translatePrime` will
	// leave (parameter) variable accesses unchanged, such that we can use the same parameter names for
	// the normal and primed predicate
	unaryBody := pred.Body().Map(t.TranslateToUnary)
	normalBody := unaryBody.Map(func(e Exp) Exp { return SIFExtendedTransformer_TranslateNormal(t, e, nil, nil) })
	primedBody := unaryBody.Map(func(e Exp) Exp { return SIFExtendedTransformer_TranslatePrime(t, e, nil, nil) })

	args := sifFormals(pred.FormalArgs())
	// normal unary predicate - p
	normalPred := NewPredicate(pred.Name(), args, normalBody, pred.Pos(), pred.Info(), pred.ErrT())
	// prime unary predicate - p'
	primedPred := NewPredicate(t.PrimedNames().Apply(pred.Name()), args, primedBody, pred.Pos(), pred.Info(), pred.ErrT())

	lowF, allLowF := rt.None[*Function](), rt.None[*Function]()
	if pred.Body().IsDefined() {
		lowF, allLowF = x.generateLowAndAllLowFuncForPred(pred)
	}
	return rt.T2([]*Predicate{normalPred, primedPred}, []rt.Option[*Function]{lowF, allLowF})
}

// generateLowAndAllLowFuncForPred generates the following two heap-dependent functions:
//
//	function `lowFName`(x..., x'...): Bool {
//	  unfolding p(x...) in unfolding p'(x'...) in LowBody[body]
//	}
//
//	function `allLowFName`(x..., x'...): Bool {
//	  unfolding p(x...) in unfolding p'(x'...) in AllLowBody[body]
//	}
func (x *SIFExtendedTransformerBase) generateLowAndAllLowFuncForPred(pred *Predicate) (rt.Option[*Function], rt.Option[*Function]) {
	t := x.me()
	rt.Require(pred.Body().IsDefined(), func() string { return "Predicates without body cannot be translated to low and alllow functions" })

	primedNamesBefore := t.PrimedNames().Clone() // make copy to restore primedNames after predicate translation
	formalArgs := sifFormals(pred.FormalArgs())
	primedParams := rt.Map1(formalArgs, func(p *LocalVarDecl) *LocalVarDecl {
		primedName := NameTransformer.GetUnusedName(p.Name())
		t.PrimedNames().Put(p.Name(), primedName)
		return sifRenamed(p, primedName)
	})

	// x..., x'...
	combinedParams := rt.Concat(formalArgs, primedParams)

	localVar := func(a *LocalVarDecl) Exp { return a.LocalVar() }
	// normal unary predicate access - p(x...)
	normalAccess := NewPredicateAccess(rt.Map1(formalArgs, localVar), pred.Name(), pred.Pos(), pred.Info(), pred.ErrT())

	// primary unary predicate access - p'(x'...)
	primedAccess := NewPredicateAccess(rt.Map1(primedParams, localVar), t.PrimedNames().Apply(pred.Name()), pred.Pos(), pred.Info(), pred.ErrT())

	access := func(a *PredicateAccess) *PredicateAccessPredicate {
		return NewPredicateAccessPredicate(a, rt.None[Exp](), NoPosition, NoInfo, NoTrafos)
	}
	// p(x...) && p'(x'...)
	preconditions := []Exp{access(normalAccess), access(primedAccess)}

	// body => unfolding p(x...) in unfolding p'(x'...) in body
	unfoldingPredicates := func(body Exp) Exp {
		return NewUnfolding(access(normalAccess),
			NewUnfolding(access(primedAccess), body, NoPosition, NoInfo, NoTrafos), NoPosition, NoInfo, NoTrafos)
	}

	lowFunc := rt.None[*Function]()
	if t.RelationalPredicates().Contains(pred) {
		lowFuncBody := unfoldingPredicates(t.TranslatePredLowFuncBody(pred.Body().Get()))
		lowFunc = rt.Some(NewFunction(NameTransformer.GetPredLowFuncName(pred), combinedParams, Bool, preconditions, nil, rt.Some(lowFuncBody), pred.Pos(), pred.Info(), pred.ErrT()))
	}

	allLowFunc := rt.None[*Function]()
	if ConfigObj.GenerateAllLowFuncs() {
		allLowFuncBody := unfoldingPredicates(t.TranslatePredAllLowFuncBody(pred.Body().Get()))
		allLowFunc = rt.Some(NewFunction(NameTransformer.GetPredAllLowFuncName(pred), combinedParams, Bool, preconditions, nil, rt.Some(allLowFuncBody), pred.Pos(), pred.Info(), pred.ErrT()))
	}

	// restore primedNames:
	t.PrimedNames().Clear()
	t.PrimedNames().PutAll(primedNamesBefore.Entries())

	return lowFunc, allLowFunc
}

// newVar and newBool are getNewVar and getNewBool with the pair unpacked.
func (x *SIFExtendedTransformerBase) newVar(name string, typ Type) (*LocalVarDecl, *LocalVar) {
	r := x.me().GetNewVar(name, typ)
	return r.F1, r.F2
}
func (x *SIFExtendedTransformerBase) newBool(name string) (*LocalVarDecl, *LocalVar) {
	r := x.me().GetNewBool(name)
	return r.F1, r.F2
}

// bypassPreamble:
//
//	bypass1 := !(p1 && !ret1 && !break1 && !cont1 && !except1 && !L1...)
//
//	bypass2 := !(p2 && !ret2 && !break2 && !cont2 && !except2 && !L2...)
func (x *SIFExtendedTransformerBase) bypassPreamble(p1 Exp, p2 Exp, ctrlVars *MethodControlFlowVars, bypass1r *LocalVar, bypass2r *LocalVar) []Stmt {
	return []Stmt{
		sifAssign(bypass1r, sifNot(ctrlVars.ActiveExecNormal(rt.Some(p1)))),
		sifAssign(bypass2r, sifNot(ctrlVars.ActiveExecPrime(rt.Some(p2)))),
	}
}

// translateWhileStmt translates a while statement into MPP.
//
//	var bypass1 := !(p1 && !ret1 && !break1 && !cont1 && !except1 && !L1...)
//	var bypass2 := !(p2 && !ret2 && !break2 && !cont2 && !except2 && !L2...)
//	if bypass1 { tmp1_1 := Normal[Target_1]; ... tmp1_N := Normal[Target_N] } // to derive that modified vars of non-active execs are unchanged
//	if bypass2 { tmp2_1 := Prime[Target_1]; ... tmp2_N := Prime[Target_N] }
//	var old_ret1 := ret1; var old_ret2 := ret2; ... // forall control variables (includes lables)
//	var idle1 := false; var idl2 := false // if invariant has InhaleExhaleExp
//	// if there is a termination measure
//	  assert Assertion[!Termination ==> low_event]
//	  assert Assertion[low(Termination)]
//	  var term_cond1, term_cond2
//	  if p1 { term_cond1 := Normal[Termination] }
//	  if p2 { term_cond2 := Prime[Termination] }
//	var p1_, p2_
//
//	while (
//	  (p1 && !ret1 && !break1 && !except1 && !L1... && !bypass1 && Normal[cond]) ||
//	  (p2 && !ret2 && !break2 && !except2 && !L2... && !bypass2 && Prime[cond])
//	)
//	  invariant Assertion[ I[ InEx(A,B) -> InEx(A, !idle1 ==> B ) ] ]< p1 && !bypass1, p2 && !bypass2 >
//	  invariant Assertion[ !term_cond1 ==> cond ]< p1 && !bypass1, p2 && !bypass2 >
//	  invariant (bypass1 ==> tmp1_1 == Normal[Target_1]) && ... (bypass1 ==> tmp1_N == Normal[Target_N])
//	  invariant (bypass2 ==> tmp2_1 == Prime[Target_1]) && ... (bypass2 ==> tmp2_N == Prime[Target_N]) // TODO REM: maybe group them
//	{
//	  // preamble
//	  cont1 := false; cont2 := false
//	  p1_ := a1 && Normal[cond]; p2_ := a2 && Prime[cond]
//	  idle1 := a1 && !Normal[cond]; idle2 := a2 && !Prime[cond]      // if invariant has InhaleExhaleExp
//	  // body
//	  Statement[body]< p1_, p2_ >
//	}
//
//	if (!bypass1 && (ret1 || break1 || except1)) || (!bypass2 && (ret2 || break2 || except2)) {
//	  ret1 := old_ret1; var ret2 := old_ret2;... // forall control variables (includes lables)
//	  inhale p1 && !ret1 && !break1 && !except1 && !L1... ==> Normal[cond]
//	  inhale p2 && !ret2 && !break2 && !except2 && !L2... ==> Prime[cond]
//
//	  // preamble
//	  cont1 := false; cont2 := false
//	  p1_ := a1 && Normal[cond]; p2_ := a2 && Prime[cond]
//	  idle1 := a1 && !Normal[cond]; idle2 := a2 && !Prime[cond]      // if invariant has InhaleExhaleExp
//	  // body
//	  Statement[body]< p1_, p2_ >
//
//	  inhale !p1_ || !(p1 && !ret1 && !break1 && !except1 && !L1..)
//	  inhale !p2_ || !(p2 && !ret2 && !break2 && !except2 && !L2..)
//	}
//
//	if !bypass1 { break1 := false; cont1 := false }
//	if !bypass2 { break2 := false; cont2 := false }
func (x *SIFExtendedTransformerBase) translateWhileStmt(w *While, ctx *TranslationContext) *Seqn {
	t := x.me()
	p1, p2, ctrlVars := ctx.P1(), ctx.P2(), ctx.CtrlVars()
	normal := func(e Exp) Exp { return SIFExtendedTransformer_TranslateNormal(t, e, p1, p2) }
	prime := func(e Exp) Exp { return SIFExtendedTransformer_TranslatePrime(t, e, p1, p2) }

	// check if we need to do a reconstruction of this loop (iff it has ret/break/except stmt or we don't optimize)
	recNeeded := !ConfigObj.OptimizeControlFlow()
	Node_Visit(w.Body(), func(n Node) (struct{}, bool) {
		switch n.(type) {
		case *SIFReturnStmt, *SIFBreakStmt, *SIFRaiseStmt, *SIFTryCatchStmt:
			recNeeded = true
			return struct{}{}, true
		}
		return struct{}{}, false
	})

	var newVarDecls []*LocalVarDecl
	//var targetValRefs = Seq[LocalVar]()
	var targetValAssigns []Stmt
	targetValEqualities1 := rt.SetOf[Exp]()
	targetValEqualities2 := rt.SetOf[Exp]()

	bypass1d, bypass1r := x.newBool("bypass1")
	bypass2d, bypass2r := x.newBool("bypass2")
	newVarDecls = append(newVarDecls, bypass1d, bypass2d)
	stmts := x.bypassPreamble(p1, p2, ctrlVars, bypass1r, bypass2r)

	// modified variables
	var targetCollectF rt.PF[Node, []*LocalVar] // TODO REM: make val
	collected := func(s *Seqn) []*LocalVar {
		return rt.Flatten(rt.Distinct(Node_DeepCollect(s, targetCollectF)))
	}
	targetCollectF = func(n Node) ([]*LocalVar, bool) {
		switch s := n.(type) {
		case *LocalVarAssign:
			return []*LocalVar{s.Lhs().(*LocalVar)}, true
		case *MethodCall:
			return s.Targets(), true
		case *NewStmt:
			return []*LocalVar{s.Lhs()}, true
		case *SIFReturnStmt:
			return []*LocalVar{ctrlVars.Ret1r().Get()}, true
		case *SIFRaiseStmt:
			return []*LocalVar{ctrlVars.Except1r().Get()}, true
		case *SIFTryCatchStmt:
			vars := collected(s.Body())
			vars = rt.Concat(vars, rt.Flatten(rt.Distinct(rt.Map1(s.CatchBlocks(), func(h *SIFExceptionHandler) []*LocalVar {
				return rt.Flatten(Node_DeepCollect(h.Body(), targetCollectF))
			}))))
			if s.ElseBlock().IsDefined() {
				vars = rt.Concat(vars, collected(s.ElseBlock().Get()))
			}
			if s.FinallyBlock().IsDefined() {
				vars = rt.Concat(vars, collected(s.FinallyBlock().Get()))
			}
			return rt.Distinct(vars), true
		}
		return nil, false
	}

	// continue and break control variables will be assigned even if there is no continue in this loop -> add to targets
	targets := rt.Distinct(rt.Flatten(Node_DeepCollect(w, targetCollectF))) // TODO REM: remove cont2 break2, they are too much
	if ctrlVars.Cont1r().IsDefined() {
		targets = append(targets, ctrlVars.Cont1r().Get(), ctrlVars.Cont2r().Get())
	}
	if ctrlVars.Break1r().IsDefined() {
		targets = append(targets, ctrlVars.Break1r().Get(), ctrlVars.Break2r().Get())
	}

	var tmpAssigns1, tmpAssigns2 []Stmt
	// tmpAssigns1 += tmp1_1 := Normal[t1]...; tmpAssigns2 += tmp1_2 := Prime[t1]...,
	// targetValEqualities1 += tmp1_1 == Normal[t1]...; targetValEqualities2 += tmp1_2 == Prime[t2])
	for _, v := range targets {
		// make sure the variable is defined outside the loop
		if t.PrimedNames().Contains(v.Name()) { // TODO REM: should be an assert, but currently fails due to cont2 break2
			tmp1d, tmp1r := x.newVar("tmp1", v.Typ())
			tmp2d, tmp2r := x.newVar("tmp2", v.Typ())
			newVarDecls = append(newVarDecls, tmp1d, tmp2d)
			//targetValRefs ++= Seq(tmp1r, tmp2r)
			tmpAssigns1 = append(tmpAssigns1, sifAssign(tmp1r, normal(v)))
			tmpAssigns2 = append(tmpAssigns2, sifAssign(tmp2r, prime(v)))
			targetValEqualities1 = targetValEqualities1.PlusAll([]Exp{sifEq(tmp1r, normal(v))})
			targetValEqualities2 = targetValEqualities2.PlusAll([]Exp{sifEq(tmp2r, prime(v))})
		}
	}
	// if bypass1 { tmp1_1 := Normal[Target_1]; ... tmp1_N := Normal[Target_N] }
	// if bypass2 { tmp2_1 := Prime[Target_1]; ... tmp2_N := Prime[Target_N] }
	if len(targets) > 0 {
		targetValAssigns = append(targetValAssigns, sifIf(bypass1r, sifSeqn(tmpAssigns1, nil), t.Skip()))
	}
	if len(targets) > 0 {
		targetValAssigns = append(targetValAssigns, sifIf(bypass2r, sifSeqn(tmpAssigns2, nil), t.Skip()))
	}

	/*if (timing){
	  val (tmp1d, tmp1r) = getNewVar("tmp1", Int)
	  val (tmp2d, tmp2r) = getNewVar("tmp2", Int)
	  newVarDecls ++= Seq(tmp1d, tmp2d)
	  val assign1 = LocalVarAssign(tmp1r, translateNormal(time.get, p1, p2))()
	  val assign2 = LocalVarAssign(tmp2r, translatePrime(time.get, p1, p2))()
	  targetValAssigns ++= Seq(assign1, assign2)
	  val eq1 = EqCmp(tmp1r, translateNormal(time.get, p1, p2))()
	  val eq2 = EqCmp(tmp2r, translatePrime(time.get, p1, p2))()
	  targetValEqualities1 ++= Seq(eq1)
	  targetValEqualities2 ++= Seq(eq2)
	}*/
	stmts = append(stmts, targetValAssigns...) // TODO REM: inline targetValAssigns

	// tmp assigns for all ctrlVars
	ctrlVarToOldMap := rt.EmptyMap[*LocalVar, *LocalVar]()
	// old_ret1 := ret1; old_ret2 := ret2; ... forall control variables (including lables)
	if recNeeded {
		for _, d := range ctrlVars.Declarations() {
			v := d.LocalVar()
			tmp1d, tmp1r := x.newBool("old" + v.Name())
			ctrlVarToOldMap = ctrlVarToOldMap.Updated(v, tmp1r)
			newVarDecls = append(newVarDecls, tmp1d)
			stmts = append(stmts, sifAssign(tmp1r, v))
		}
	}

	// (p1 && !ret1 && !break1 && !except1 && !L1... && !bypass1 && Normal[cond]) ||
	// (p2 && !ret2 && !break2 && !except2 && !L2... && !bypass2 && Prime[cond])
	newCond := sifOr(
		sifAnd(sifAnd(ctrlVars.ActiveExecNoContNormal(rt.Some(p1)), sifNot(bypass1r)), normal(w.Cond())),
		sifAnd(sifAnd(ctrlVars.ActiveExecNoContPrime(rt.Some(p2)), sifNot(bypass2r)), prime(w.Cond())))
	var bodyPreamble []Stmt
	// cont1 := false; cont2 := false
	if ctrlVars.Cont1r().IsDefined() {
		bodyPreamble = append(bodyPreamble, sifAssign(ctrlVars.Cont1r().Get(), sifFalse()), sifAssign(ctrlVars.Cont2r().Get(), sifFalse()))
	}
	// var p1 := a1 && Normal[cond]; var p2 := a2 && Prime[cond]
	p1d, p1r := x.newBool("p1")
	p2d, p2r := x.newBool("p2")
	newVarDecls = append(newVarDecls, p1d, p2d)
	p1Assign := sifAssign(p1r, sifAnd(ctrlVars.ActiveExecNormal(rt.Some(p1)), normal(w.Cond())))
	p2Assign := sifAssign(p2r, sifAnd(ctrlVars.ActiveExecPrime(rt.Some(p2)), prime(w.Cond())))
	bodyPreamble = append(bodyPreamble, p1Assign, p2Assign)

	newStdInvs := w.Invs()
	// check if there is an InhaleExhaleExp in invariants
	if rt.Exists(w.Invs(), func(inv Exp) bool { return Node_Contains2[*InhaleExhaleExp](inv) }) {
		idle1d, idle1r := x.newBool("idle1")
		idle2d, idle2r := x.newBool("idle2")
		t.PrimedNames().Put(idle1r.Name(), idle2r.Name())
		newVarDecls = append(newVarDecls, idle1d, idle2d)
		// assign false before the loop
		stmts = append(stmts, sifAssign(idle1r, sifFalse()), sifAssign(idle2r, sifFalse()))
		// assign inside loop body that the execution is idling
		idle1Assign := sifAssign(idle1r, sifAnd(ctrlVars.ActiveExecNormal(rt.Some(p1)), sifNot(normal(w.Cond()))))
		idle2Assign := sifAssign(idle2r, sifAnd(ctrlVars.ActiveExecPrime(rt.Some(p2)), sifNot(prime(w.Cond()))))
		bodyPreamble = append(bodyPreamble, idle1Assign, idle2Assign)
		// make all exhales of InhaleExhales dependent on not idling
		newStdInvs = rt.Map1(newStdInvs, func(inv Exp) Exp {
			return inv.Transform(func(n Node) (Node, bool) {
				if ie, ok := n.(*InhaleExhaleExp); ok {
					return NewInhaleExhaleExp(ie.In(), sifImplies(sifNot(idle1r), ie.Ex()), ie.Pos(), ie.Info(), ie.ErrT()), true
				}
				return nil, false
			}, Traverse.Innermost()).(Exp)
		})
	}

	// --- Terminates ---
	terminates := x.lastTerminates(w.Invs())
	if terminates.IsDefined() {
		term := terminates.Get()
		for _, tc := range x.terminationChannelsLowChecks(term, ctx) {
			stmts = append(stmts, NewAssert(tc, tc.Pos(), tc.Info(), tc.ErrT()))
		}
		cond1d, cond1r := x.newBool("cond")
		cond2d, cond2r := x.newBool("cond")
		t.PrimedNames().Put(cond1r.Name(), cond2r.Name())
		newVarDecls = append(newVarDecls, cond1d, cond2d)
		stmts = append(stmts,
			sifIf(p1, sifSeqn([]Stmt{sifAssign(cond1r, normal(term.Cond()))}, nil), t.Skip()),
			sifIf(p2, sifSeqn([]Stmt{sifAssign(cond2r, prime(term.Cond()))}, nil), t.Skip()))
		notTight := NewErrTrafo(func(AbstractVerificationError) (AbstractVerificationError, bool) {
			return NewSIFTerminationChannelCheckFailed(term, NewSIFTermCondNotTight(term), false), true
		})
		newStdInvs = rt.Append[Exp](newStdInvs, NewImplies(sifNot(cond1r), w.Cond(), term.Pos(), term.Info(), MakeTrafoPair.Apply(notTight, term.ErrT())))
	}

	invCtx := ctx.withActs(sifAnd(p1, sifNot(bypass1r)), sifAnd(p2, sifNot(bypass2r)), ctrlVars)
	/*
	   val invCtx = ctx.copy(
	     p1 = ctrlVars.activeExecNoContNormal(Some(p1)),
	     p2 = ctrlVars.activeExecNoContPrime(Some(p2))
	   )
	*/
	newStdInvs = t.SimplifyConditions(rt.Map1(newStdInvs, func(e Exp) Exp { return t.TranslateSIFAss(e, invCtx, invCtx) }))
	newInvs := rt.Concat(newStdInvs,
		rt.Up[Exp](rt.SetFromSeq(rt.Map1(targetValEqualities1.ToSeq(), func(e Exp) Exp { return sifImplies(bypass1r, e) })).ToSeq()),
		rt.Up[Exp](rt.SetFromSeq(rt.Map1(targetValEqualities2.ToSeq(), func(e Exp) Exp { return sifImplies(bypass2r, e) })).ToSeq()))

	bodyRes := t.TranslateStatement(w.Body(), ctx.withActs(p1r, p2r, ctrlVars))
	/*val bodyPostamble = Seq(
	  Inhale(Or(Not(p1)(), ctrlVars.activeExecNoContNormal(None))())(),
	  Inhale(Or(Not(p2)(), ctrlVars.activeExecNoContPrime(None))())()
	)*/
	stmts = append(stmts, NewWhile(newCond, newInvs, sifSeqn(rt.Append(bodyPreamble, bodyRes), nil), NoPosition, NoInfo, NoTrafos))

	// loop reconstruction
	if recNeeded {
		anyOf := func(vs ...rt.Option[*LocalVar]) Exp {
			return rt.ReduceRight(rt.Up[Exp](sifDefined(vs...)), func(l, r Exp) Exp { return sifOr(l, r) })
		}
		// !bypass1 && (ret1 || break1 || except1)
		recCond1 := sifAnd(sifNot(bypass1r), anyOf(ctrlVars.Ret1r(), ctrlVars.Break1r(), ctrlVars.Except1r()))
		// !bypass2 && (ret2 || break2 || except2)
		recCond2 := sifAnd(sifNot(bypass2r), anyOf(ctrlVars.Ret2r(), ctrlVars.Break2r(), ctrlVars.Except2r()))
		// (!bypass1 && (ret1 || break1 || except1)) || (!bypass2 && (ret2 || break2 || except2))
		recCond := sifOr(recCond1, recCond2)
		ctrlVarAssigns := rt.Map1(ctrlVars.Declarations(), func(d *LocalVarDecl) Stmt {
			v := d.LocalVar()
			return sifAssign(v, ctrlVarToOldMap.Apply(v))
		})
		// inhale p1 && !ret1 && !break1 && !except1 && !L1... ==> Normal[cond]
		// inhale p2 && !ret2 && !break2 && !except2 && !L2... ==> Prime[cond]
		// (As upstream, the second inhale also uses activeExecNoContNormal.)
		recInhales := []Stmt{ //newStdInvs.map(i => Inhale(i)()) :+
			sifInhale(sifImplies(ctrlVars.ActiveExecNoContNormal(rt.Some(p1)), normal(w.Cond()))),
			sifInhale(sifImplies(ctrlVars.ActiveExecNoContNormal(rt.Some(p2)), prime(w.Cond()))),
		}
		// inhale !p1_ || !(p1 && !ret1 && !break1 && !except1 && !L1..)
		// inhale !p2_ || !(p2 && !ret2 && !break2 && !except2 && !L2..)
		recKillInhales := []Stmt{
			sifInhale(sifOr(sifNot(p1r), sifNot(ctrlVars.ActiveExecNoContNormal(rt.None[Exp]())))),
			sifInhale(sifOr(sifNot(p2r), sifNot(ctrlVars.ActiveExecNoContPrime(rt.None[Exp]())))),
		}
		recThn := sifSeqn(rt.Concat(ctrlVarAssigns, recInhales, bodyPreamble, []Stmt{bodyRes}, recKillInhales), nil)
		stmts = append(stmts, NewIf(recCond, recThn, t.Skip(), NoPosition, NewSimpleInfo([]string{"Loop Reconstruction.\n  "}), NoTrafos))
	}

	// if !bypass1 { break1 := false; cont1 := false }
	// if !bypass2 { break2 := false; cont2 := false }
	if len(sifDefined(ctrlVars.Break1r(), ctrlVars.Cont1r())) > 0 {
		reset := func(vs []*LocalVar) *Seqn {
			return sifSeqn(rt.Map1(vs, func(v *LocalVar) Stmt { return sifAssign(v, sifFalse()) }), nil)
		}
		stmts = append(stmts,
			sifIf(sifNot(bypass1r), reset(sifDefined(ctrlVars.Break1r(), ctrlVars.Cont1r())), t.Skip()),
			sifIf(sifNot(bypass2r), reset(sifDefined(ctrlVars.Break2r(), ctrlVars.Cont2r())), t.Skip()))
	}
	return sifSeqn(stmts, rt.Up[Declaration](newVarDecls))
}

// translateTryCatchStmt translates a try/catch block into MPP.
func (x *SIFExtendedTransformerBase) translateTryCatchStmt(tryStmt *SIFTryCatchStmt, ctx *TranslationContext) *Seqn {
	t := x.me()
	p1, p2, ctrlVars := ctx.P1(), ctx.P2(), ctx.CtrlVars()
	var stmts []Stmt
	var newVarDecls []*LocalVarDecl
	hasFinally := tryStmt.FinallyBlock().IsDefined()
	// bypass preamble
	bypass1d, bypass1r := x.newBool("bypass1")
	bypass2d, bypass2r := x.newBool("bypass2")
	newVarDecls = append(newVarDecls, bypass1d, bypass2d)
	stmts = append(stmts, x.bypassPreamble(p1, p2, ctrlVars, bypass1r, bypass2r)...)
	// assigning old values of ret and except flags
	oldAssign := func(ctrl rt.Option[*LocalVar], name string) rt.Option[*LocalVar] {
		if ctrl.IsEmpty() {
			return rt.None[*LocalVar]()
		}
		decl, v := x.newBool(name)
		newVarDecls = append(newVarDecls, decl)
		stmts = append(stmts, sifAssign(v, ctrl.Get()))
		return rt.Some(v)
	}
	var oldret1r, oldret2r, oldbreak1r, oldbreak2r, oldcont1r, oldcont2r, oldexcept1r, oldexcept2r rt.Option[*LocalVar]
	if hasFinally {
		oldret1r = oldAssign(ctrlVars.Ret1r(), "oldret1")
		oldret2r = oldAssign(ctrlVars.Ret2r(), "oldret2")
		oldbreak1r = oldAssign(ctrlVars.Break1r(), "oldbreak1")
		oldbreak2r = oldAssign(ctrlVars.Break2r(), "oldbreak2")
		oldcont1r = oldAssign(ctrlVars.Cont1r(), "oldcont1")
		oldcont2r = oldAssign(ctrlVars.Cont2r(), "oldcont2")
		oldexcept1r = oldAssign(ctrlVars.Except1r(), "oldexcept1")
		oldexcept2r = oldAssign(ctrlVars.Except2r(), "oldexcept2")
	}
	// translate try body
	stmts = append(stmts, t.TranslateStatement(tryStmt.Body(), ctx))
	// create variable 'thisexcept', to express that we had an exception in this tryblock
	thisexcept1d, thisexcept1r := x.newBool("thisexcept1")
	thisexcept2d, thisexcept2r := x.newBool("thisexcept2")
	newVarDecls = append(newVarDecls, thisexcept1d, thisexcept2d)
	stmts = append(stmts, sifAssign(thisexcept1r, sifAnd(ctrlVars.Except1r().Get(), sifNot(bypass1r))))
	stmts = append(stmts, sifAssign(thisexcept2r, sifAnd(ctrlVars.Except2r().Get(), sifNot(bypass2r))))
	// translate the exception handlers
	for _, handler := range tryStmt.CatchBlocks() {
		p1d, p1r := x.newBool("p1")
		p2d, p2r := x.newBool("p2")
		newVarDecls = append(newVarDecls, p1d, p2d)
		stmts = append(stmts,
			sifAssign(p1r, sifAnd(p1, sifAnd(thisexcept1r, SIFExtendedTransformer_TranslateNormal(t, handler.Exception(), p1, p2)))),
			sifAssign(p2r, sifAnd(p2, sifAnd(thisexcept2r, SIFExtendedTransformer_TranslatePrime(t, handler.Exception(), p1, p2)))),
			sifIf(p1r, sifSeqn([]Stmt{sifAssign(ctrlVars.Except1r().Get(), sifFalse())}, nil), t.Skip()),
			sifIf(p2r, sifSeqn([]Stmt{sifAssign(ctrlVars.Except2r().Get(), sifFalse())}, nil), t.Skip()))
		stmtCtx := ctx.withActs(p1r, p2r, ctrlVars)
		stmts = append(stmts, t.TranslateStatement(handler.Body(), stmtCtx))
		// assign null to error variable if exception was caught
		stmts = append(stmts, t.TranslateStatement(sifAssign(handler.ErrVar(), NewNullLit(NoPosition, NoInfo, NoTrafos)), ctx))
	}
	// translate the else block
	if tryStmt.ElseBlock().IsDefined() {
		p1d2, p1r2 := x.newBool("p1")
		p2d2, p2r2 := x.newBool("p2")
		newVarDecls = append(newVarDecls, p1d2, p2d2)
		stmts = append(stmts, sifAssign(p1r2, sifAnd(p1, sifNot(thisexcept1r))))
		stmts = append(stmts, sifAssign(p2r2, sifAnd(p2, sifNot(thisexcept2r))))
		stmtCtx := ctx.withActs(p1r2, p2r2, ctrlVars)
		stmts = append(stmts, t.TranslateStatement(tryStmt.ElseBlock().Get(), stmtCtx))
	}
	// translate the finally block
	if hasFinally {
		type tmpAssign struct {
			tmp       *LocalVar
			ctrl, old rt.Option[*LocalVar]
		}
		tmpAssigns := func(tuples ...tmpAssign) []Stmt {
			var out []Stmt
			for _, tuple := range tuples {
				if tuple.ctrl.IsDefined() {
					out = append(out, sifAssign(tuple.tmp, tuple.ctrl.Get()), sifAssign(tuple.ctrl.Get(), tuple.old.Get()))
				}
			}
			return out
		}
		type tmpReAssign struct {
			tmp    *LocalVar
			ctrl   rt.Option[*LocalVar]
			unless rt.Option[[]rt.Option[*LocalVar]]
		}
		tmpReAssigns := func(tuples ...tmpReAssign) []Stmt {
			var out []Stmt
			for _, tuple := range tuples {
				if tuple.ctrl.IsEmpty() {
					continue
				}
				ctrl := tuple.ctrl.Get()
				if tuple.unless.IsEmpty() {
					out = append(out, sifAssign(ctrl, sifOr(ctrl, tuple.tmp)))
				} else {
					negatedUnless := rt.Map1(rt.FlattenOptions(tuple.unless.Get()), func(v *LocalVar) Exp { return sifNot(v) })
					out = append(out, sifAssign(ctrl, sifOr(ctrl, sifAnd(tuple.tmp, t.BigAnd(negatedUnless, NoPosition, NoInfo, NoTrafos)))))
				}
			}
			return out
		}

		// store ret and except in tmp variables
		tmpret1d, tmpret1r := x.newBool("tmp_ret1")
		tmpret2d, tmpret2r := x.newBool("tmp_ret2")
		tmpbreak1d, tmpbreak1r := x.newBool("tmp_break1")
		tmpbreak2d, tmpbreak2r := x.newBool("tmp_break2")
		tmpcont1d, tmpcont1r := x.newBool("tmp_cont1")
		tmpcont2d, tmpcont2r := x.newBool("tmp_cont2")
		tmpexcept1d, tmpexcept1r := x.newBool("tmp_except1")
		tmpexcept2d, tmpexcept2r := x.newBool("tmp_except2")
		newVarDecls = append(newVarDecls, tmpret1d, tmpret2d, tmpbreak1d, tmpbreak2d, tmpcont1d, tmpcont2d,
			tmpexcept1d, tmpexcept2d)
		tmpAssigns1 := tmpAssigns(
			tmpAssign{tmpret1r, ctrlVars.Ret1r(), oldret1r},
			tmpAssign{tmpbreak1r, ctrlVars.Break1r(), oldbreak1r},
			tmpAssign{tmpcont1r, ctrlVars.Cont1r(), oldcont1r},
			tmpAssign{tmpexcept1r, ctrlVars.Except1r(), oldexcept1r})
		tmpAssigns2 := tmpAssigns(
			tmpAssign{tmpret2r, ctrlVars.Ret2r(), oldret2r},
			tmpAssign{tmpbreak2r, ctrlVars.Break2r(), oldbreak2r},
			tmpAssign{tmpcont2r, ctrlVars.Cont2r(), oldcont2r},
			tmpAssign{tmpexcept2r, ctrlVars.Except2r(), oldexcept2r})
		stmts = append(stmts, sifIf(p1, sifSeqn(tmpAssigns1, nil), t.Skip()))
		stmts = append(stmts, sifIf(p2, sifSeqn(tmpAssigns2, nil), t.Skip()))
		stmts = append(stmts, t.TranslateStatement(tryStmt.FinallyBlock().Get(), ctx))
		always := rt.None[[]rt.Option[*LocalVar]]()
		tmpReAssigns1 := tmpReAssigns(
			tmpReAssign{tmpexcept1r, ctrlVars.Except1r(), rt.Some([]rt.Option[*LocalVar]{ctrlVars.Ret1r(), ctrlVars.Break1r()})},
			tmpReAssign{tmpret1r, ctrlVars.Ret1r(), always},
			tmpReAssign{tmpbreak1r, ctrlVars.Break1r(), always},
			tmpReAssign{tmpcont1r, ctrlVars.Cont1r(), always})
		tmpReAssigns2 := tmpReAssigns(
			tmpReAssign{tmpexcept2r, ctrlVars.Except2r(), rt.Some([]rt.Option[*LocalVar]{ctrlVars.Ret2r(), ctrlVars.Break2r()})},
			tmpReAssign{tmpret2r, ctrlVars.Ret2r(), always},
			tmpReAssign{tmpbreak2r, ctrlVars.Break2r(), always},
			tmpReAssign{tmpcont2r, ctrlVars.Cont2r(), always})
		stmts = append(stmts, sifIf(p1, sifSeqn(tmpReAssigns1, nil), t.Skip()))
		stmts = append(stmts, sifIf(p2, sifSeqn(tmpReAssigns2, nil), t.Skip()))
	}
	return NewSeqn(stmts, rt.Up[Declaration](newVarDecls), NoPosition, NewSimpleInfo([]string{"Try/catch block\n  "}), NoTrafos)
}

// TranslateStatement:
//
//	define Statement
//
//	Statement[]
func (x *SIFExtendedTransformerBase) TranslateStatement(s Stmt, ctx *TranslationContext) Stmt {
	t := x.me()
	p1, p2, ctrlVars := ctx.P1(), ctx.P2(), ctx.CtrlVars()
	act1 := ctrlVars.ActiveExecNormal(rt.Some(p1)) // lazy upstream; both are pure
	act2 := ctrlVars.ActiveExecPrime(rt.Some(p2))
	normal := func(e Exp) Exp { return SIFExtendedTransformer_TranslateNormal(t, e, p1, p2) }
	prime := func(e Exp) Exp { return SIFExtendedTransformer_TranslatePrime(t, e, p1, p2) }
	normalVar := func(v Exp) *LocalVar { return SIFExtendedTransformer_TranslateNormal(t, v.(*LocalVar), p1, p2) }
	primeVar := func(v Exp) *LocalVar { return SIFExtendedTransformer_TranslatePrime(t, v.(*LocalVar), p1, p2) }
	one := func(s Stmt) *Seqn { return sifSeqn([]Stmt{s}, nil) }

	// if a1 { ift1 }; if a2 { ift2 }; if p1 { time1 += 1 }; if p2 { time1 += 1 };
	executeConditionally := func(ift1 *Seqn, ift2 *Seqn) Stmt {
		a1 := sifIf(act1, ift1, t.Skip())
		a2 := sifIf(act2, ift2, t.Skip())
		return sifSeqn([]Stmt{a1, a2, t.IncrementTime(p1, p2)}, nil)
	}

	// if a1 { to1 := v1 }; if a2 { to2 := v2 }; if p1 { time1 += 1 }; if p2 { time1 += 1 };
	translateAssignment := func(to1 *LocalVar, v1 Exp, to2 *LocalVar, v2 Exp, orig Stmt) Stmt {
		return executeConditionally(
			one(NewLocalVarAssign(to1, v1, orig.Pos(), orig.Info(), orig.ErrT())),
			one(NewLocalVarAssign(to2, v2, orig.Pos(), orig.Info(), orig.ErrT())))
	}

	// Return true if the statement can be bunched together with others, without doing the interleaving of the
	// two executions, thus saving on the number of if-statements generated.
	isCompressible := func(s Stmt) bool {
		switch i := s.(type) {
		case *LocalVarAssign:
			return true
		case *Inhale:
			return t.IsUnary(i.Exp())
		case *Exhale:
			return t.IsUnary(i.Exp())
		case *SIFReturnStmt, *SIFBreakStmt, *SIFContinueStmt:
			return true
		case *Goto, *Label:
			return false
		}
		return false
	}

	// Do the translation of a statement without wrapping it in an if statement.
	// Just returns the two versions (normal and prime) in a tuple,
	// to allow putting multiple statements in an if block.
	// Requires isCompressible(s).
	//
	// define StmtPartial
	//
	// StmtPartial[x := e] -> ( Normal[x] := Normal[e], Prime[x] := Prime[e] )
	// StmtPartial[e1.f := e2] -> ( e1.f := e2, Prime[e1.f] := Prime[e2] )
	// StmtPartial[inhale e] -> (inhale Normal[e], inhale Prime[e])
	// StmtPartial[exhale e] -> (exhale Normal[e], exhale Prime[e])
	// StmtPartial[break] -> (break1 := true, break2 := true)
	// StmtPartial[continue] -> (cont1 := true, cont2 := true)
	// StmtPartial[return v := e] -> (Normal[v] := Normal[e]; ret1 := true, Prime[v] := Prime[e]; ret2 := true)
	translateStmtPartial := func(s Stmt) (Stmt, Stmt) {
		rt.Assert(isCompressible(s), nil)
		pos, info, errT := s.Pos(), s.Info(), s.ErrT()
		setTrue := func(v rt.Option[*LocalVar]) Stmt { return NewLocalVarAssign(v.Get(), sifTrue(), pos, info, errT) }
		switch s := s.(type) {
		case *LocalVarAssign:
			// ( Normal[lhs] := Normal[rhs], Prime[lhs] := Prime[rhs] )
			return NewLocalVarAssign(normalVar(s.Lhs()), normal(s.Rhs()), pos, info, errT),
				NewLocalVarAssign(primeVar(s.Lhs()), prime(s.Rhs()), pos, info, errT)
		case *FieldAssign:
			// ( lhs := rhs, Prime[lhs] := Prime[rhs] )
			return s, // TODO CHECK: why is translateNormal not used
				NewFieldAssign(SIFExtendedTransformer_TranslatePrime(t, s.Lhs().(*FieldAccess), p1, p2), prime(s.Rhs()), pos, info, errT)
		case *Inhale:
			// ( inhale Normal[e], inhale Prime[e] )
			return NewInhale(normal(s.Exp()), pos, info, errT), NewInhale(prime(s.Exp()), pos, info, errT)
		case *Exhale:
			// ( exhale Normal[e], exhale Prime[e] )
			return NewExhale(normal(s.Exp()), pos, info, errT), NewExhale(prime(s.Exp()), pos, info, errT)
		case *SIFBreakStmt:
			// TODO
			// ( break1 := true, break2 := true )
			return setTrue(ctrlVars.Break1r()), setTrue(ctrlVars.Break2r())
		case *SIFContinueStmt:
			// ( cont1 := true, cont2 := true )
			return setTrue(ctrlVars.Cont1r()), setTrue(ctrlVars.Cont2r())
		case *SIFReturnStmt:
			// ( Normal[resVar] := Normal[e]; ret1 := true, Prime[resVar] := Prime[e]; ret2 := true )
			// TODO
			var assign1, assign2 []Stmt
			if s.ResVar().IsDefined() {
				rv := s.ResVar().Get()
				assign1 = []Stmt{NewLocalVarAssign(normalVar(rv), normal(s.Exp().Get()), pos, info, errT)}
				assign2 = []Stmt{NewLocalVarAssign(primeVar(rv), prime(s.Exp().Get()), pos, info, errT)}
			}
			return sifSeqn(rt.Append[Stmt](assign1, sifAssign(ctrlVars.Ret1r().Get(), sifTrue())), nil),
				sifSeqn(rt.Append[Stmt](assign2, sifAssign(ctrlVars.Ret2r().Get(), sifTrue())), nil)
		}
		panic(rt.NewIllegalArgumentException(fmt.Sprintf("The statement %s can't be translated partially", rt.Str(s))))
	}

	// translate the statements of `in`, splitting statements into blocks as late as possible.
	optimizeSequential := func(s *Seqn) []Stmt {
		// split after return, break, continue, raise b.c. the ctrlVars will have changed
		sequenceSplit := func(in []Stmt) ([]Stmt, []Stmt) {
			stop := false
			return rt.Span(in, func(stmt Stmt) bool {
				oldStop := stop
				switch stmt.(type) {
				case *SIFReturnStmt, *SIFBreakStmt, *SIFContinueStmt, *SIFRaiseStmt:
					stop = true
				}
				return !oldStop && isCompressible(stmt)
			})
		}

		var newStmts []Stmt
		comp, rest := sequenceSplit(s.Ss())
		//      println("optimizing compressible statements:")
		for len(comp) > 0 || len(rest) > 0 { // TODO CHECK: if comp.isEmpty then why not optimize afterwards?
			//        println(s"split into comp: $comp and rest: $rest")
			// collect all compressible statements we have until here
			if len(comp) > 0 {
				var fstExComp, secExComp []Stmt
				for _, stmt := range comp {
					fst, sec := translateStmtPartial(stmt)
					fstExComp, secExComp = append(fstExComp, fst), append(secExComp, sec)
				}
				newStmts = append(newStmts, executeConditionally(sifSeqn(fstExComp, nil), sifSeqn(secExComp, nil)))
			}
			// translate all non-compressible statements
			var nonComp []Stmt
			nonComp, rest = rt.Span(rest, func(stmt Stmt) bool { return !isCompressible(stmt) })
			//        println(s"split into non-comp: $nonComp and rest: $rest")
			for _, stmt := range nonComp {
				newStmts = append(newStmts, t.TranslateStatement(stmt, ctx))
			}
			// start anew
			comp, rest = sequenceSplit(rest)
		}

		return newStmts
	}

	actCtx := func() *TranslationContext { return ctx.withActs(act1, act2, ctrlVars) }

	switch n := s.(type) {
	// if a1 { N[lhs] := N[rhs] }; if a2 { P[lhs] := P[rhs] };  (timing omitted)
	case *LocalVarAssign:
		return translateAssignment(normalVar(n.Lhs()), normal(n.Rhs()), primeVar(n.Lhs()), prime(n.Rhs()), n)
	// if a1 { lhs := rhs }; if a2 { P[lhs] := P[rhs] }
	case *FieldAssign: // TODO BUG: no update of timing
		return executeConditionally(one(n),
			one(NewFieldAssign(SIFExtendedTransformer_TranslatePrime(t, n.Lhs().(*FieldAccess), p1, p2), prime(n.Rhs()), n.Pos(), n.Info(), n.ErrT())))
	// var tmp; tmp := new(fields...,fields'...); if a1 { lhs := tmp }; if a2 { P[lhs] := tmp }
	case *NewStmt:
		allFields := rt.Concat(n.Fields(), rt.Map1(n.Fields(), func(f *Field) *Field { return t.NewFields().Apply(f.Name()) }))
		tmpd, tmpr := x.newVar("tmp", Ref)
		newNew := NewNewStmt(tmpr, allFields, NoPosition, NoInfo, NoTrafos)
		/*val allFieldAssigns = allFields.map { f =>
		  val (hd, hr) = getNewVar("havoc", f.typ)
		  val fieldAcc = FieldAccess(tmpr, f)()
		  Seqn(Seq(FieldAssign(fieldAcc, hr)()), Seq(hd))()
		}*/
		assign1 := sifIf(act1, one(sifAssign(n.Lhs(), tmpr)), t.Skip())
		assign2 := sifIf(act2, one(sifAssign(primeVar(n.Lhs()), tmpr)), t.Skip())
		return sifSeqn([]Stmt{newNew /*allFieldAssigns ++*/, assign1, assign2, t.IncrementTime(p1, p2)}, []Declaration{tmpd})

	// var p1_, p2_, p3_, p4_;
	// p1_ := a1 && Normal[cond]; p2_ := a2 && Prime[cond]; p3_ := a1 && !Normal[cond]; p4 := a2 && !Prime[cond]
	// if p1 { time1 += 1 }; if p2 { time2 += 1 }
	// Statement[thn]<p1_, p2_>
	// Statement[els]<p3_, p4_>
	case *If:
		p1d, p1r := x.newBool("p1")
		p2d, p2r := x.newBool("p2")
		p3d, p3r := x.newBool("p3")
		p4d, p4r := x.newBool("p4")

		assign := func(v *LocalVar, e Exp) Stmt { return NewLocalVarAssign(v, e, n.Pos(), n.Info(), n.ErrT()) }
		p1Assign := assign(p1r, sifAnd(act1, normal(n.Cond())))
		p2Assign := assign(p2r, sifAnd(act2, prime(n.Cond())))
		p3Assign := assign(p3r, sifAnd(act1, sifNot(normal(n.Cond()))))
		p4Assign := assign(p4r, sifAnd(act2, sifNot(prime(n.Cond()))))

		thnCtx := ctx.withActs(p1r, p2r, ctrlVars)
		elsCtx := ctx.withActs(p3r, p4r, ctrlVars)
		thnRes := t.TranslateStatement(n.Thn(), thnCtx)
		elsRes := t.TranslateStatement(n.Els(), elsCtx)
		return sifSeqn([]Stmt{p1Assign, p2Assign, p3Assign, p4Assign, t.IncrementTime(p1, p2), thnRes, elsRes}, []Declaration{p1d, p2d, p3d, p4d})

	case *While:
		return x.translateWhileStmt(n, ctx)

	// if a1 || a2 {
	//   var tmp1_1, ..., tmp1_N, tmp2_1, ..., tmp2_N;
	//   var tmp3_1, ..., tmp3_M, tmp4_1, ..., tmp4_M;
	//   if a1 { tmp1_1 := e1; ... tmp1_N := eN; }
	//   if a2 { tmp2_1 := P[e1]; ... tmp2_N := P[eN]; }
	//   tmp3_1, ..., tmp3_M, tmp4_1, ..., tmp4_M := m(a1, a2, tmp1_1, ..., tmp1_N, tmp2_1, ..., tmp2_N)
	//   if a1 { r1 := tmp3_1; ... rM := tmp3_M; }
	//   if a2 { P[r1] := tmp4_1; ... P[rM] := tmp4_M }
	// }
	case *MethodCall:
		var argDecls []Declaration
		newArgs := []Exp{act1, act2}
		var argAssigns1, argAssigns2 []Stmt

		if t.Timing() {
			newArgs = append(newArgs, t.Time().Get(), primeVar(t.Time().Get()))
		}

		// tmp1_1 := e1; tmp2_1 := P[e1]; ... tmp1_N := eN; tmp2_N := P[eN]
		for _, a := range n.Args() {
			tmp1d, tmp1r := x.newVar("tmp1", a.Typ())
			tmp2d, tmp2r := x.newVar("tmp2", a.Typ())
			argDecls = append(argDecls, tmp1d, tmp2d)
			newArgs = append(newArgs, tmp1r, tmp2r)
			argAssigns1 = append(argAssigns1, sifAssign(tmp1r, a))
			argAssigns2 = append(argAssigns2, sifAssign(tmp2r, prime(a)))
		}
		argAssignsConditional := []Stmt{
			sifIf(act1, sifSeqn(argAssigns1, nil), t.Skip()),
			sifIf(act2, sifSeqn(argAssigns2, nil), t.Skip()),
		}

		var targetDecls []Declaration
		var newTargets []*LocalVar
		var targetAssigns1, targetAssigns2 []Stmt

		if t.Timing() {
			newTargets = append(newTargets, t.Time().Get(), primeVar(t.Time().Get()))
		}

		for _, v := range n.Targets() {
			tmp1d, tmp1r := x.newVar("tmp1", v.Typ())
			tmp2d, tmp2r := x.newVar("tmp2", v.Typ())
			targetDecls = append(targetDecls, tmp1d, tmp2d)
			newTargets = append(newTargets, tmp1r, tmp2r)
			targetAssigns1 = append(targetAssigns1, sifAssign(v, tmp1r))
			targetAssigns2 = append(targetAssigns2, sifAssign(primeVar(v), tmp2r))
		}
		var targetAssignsConditional []Stmt
		if len(n.Targets()) > 0 {
			targetAssignsConditional = []Stmt{
				sifIf(act1, sifSeqn(targetAssigns1, nil), t.Skip()),
				sifIf(act2, sifSeqn(targetAssigns2, nil), t.Skip()),
			}
		}

		call := NewMethodCall(n.MethodName(), newArgs, newTargets, n.Pos(), n.Info(), n.ErrT())
		return NewIf(sifOr(act1, act2),
			sifSeqn(rt.Concat(argAssignsConditional, []Stmt{call}, targetAssignsConditional), rt.Concat(argDecls, targetDecls)),
			t.Skip(), NoPosition, NewSimpleInfo([]string{fmt.Sprintf("Method call: %s\n  ", n.MethodName())}), NoTrafos)

	case *Seqn:
		seq := n
		if ConfigObj.OptimizeSequential() {
			seq = t.FlattenSeqn(n)
		}
		var newDecls []Declaration
		for _, d := range rt.CollectType[*LocalVarDecl](seq.ScopedDecls()) { // add prime local variable declarations
			newName := NameTransformer.GetUnusedName(d.Name())
			t.PrimedNames().Put(d.Name(), newName)
			newDecls = append(newDecls, d, NewLocalVarDecl(newName, d.Typ(), NoPosition, NoInfo, NoTrafos))
		}
		newDecls = append(newDecls, rt.Up[Declaration](rt.CollectType[*Label](seq.ScopedDecls()))...)
		var newStmts []Stmt
		if ConfigObj.OptimizeSequential() {
			newStmts = optimizeSequential(seq) // optimize if configured
		} else {
			newStmts = rt.Map1(seq.Ss(), func(stmt Stmt) Stmt { return t.TranslateStatement(stmt, ctx) }) // otherwise, just translate every statement separately
		}
		return sifSeqn(newStmts, newDecls)

	// assert/exhale/assume/inhale Assertion[ass]
	case *Assert:
		newCtx := actCtx()
		if info := Info_GetUniqueInfo[*SIFInfo](n.Info()); info.IsDefined() && info.Get().ContinueUnaware() {
			newCtx = ctx.withActs(ctrlVars.ActiveExecNoContNormal(rt.Some(p1)), ctrlVars.ActiveExecNoContPrime(rt.Some(p2)), ctrlVars)
		}
		return NewAssert(t.TranslateSIFAss(n.Exp(), newCtx, nil), n.Pos(), n.Info(), t.FwTs(n, n))
	case *Assume:
		return NewAssume(t.TranslateSIFAss(n.Exp(), actCtx(), nil), n.Pos(), n.Info(), t.FwTs(n, n))
	case *Inhale:
		if _, isFalse := n.Exp().(*FalseLit); isFalse {
			return n
		}
		return NewInhale(t.TranslateSIFAss(n.Exp(), actCtx(), nil), n.Pos(), n.Info(), t.FwTs(n, n))
	case *Exhale:
		return NewExhale(t.TranslateSIFAss(n.Exp(), actCtx(), nil), n.Pos(), n.Info(), t.FwTs(n, n))
	case *LocalVarDeclStmt:
		return n

	// if unfolded predicate is not relational:
	//   skip; unfold acc(p(e...),w); unfold acc(p'(P[e...]), P[w])
	// otherwise:
	//   assert lhs && perm(p(e...)) >= write && perm(p'(P[e...])) >= write ==> q(e...,P[e...]) == True
	//   unfold acc(p(e...),w); unfold acc(p'(P[e...]), P[w])
	// where (q, lhs) = getPredicateLowFuncExp(p)
	case *Unfold:
		loc := n.Acc().Loc().(*PredicateAccess)
		predicate2 := NewPredicateAccess( // p'(P[e...])
			sifPrimed(t, loc.Args(), p1, p2), t.PrimedNames().Apply(loc.PredicateName()), NoPosition, NoInfo, NoTrafos)
		low := t.GetPredicateLowFuncExp(loc.PredicateName(), ctx, rt.None[rt.Tuple2[Exp, Exp]]())
		lowFunc, lhs := low.F1, low.F2
		// skip // if unfolded predicate is not relational
		// assert lhs && perm(p(e...)) >= write && perm(p'(P[e...])) >= write ==> q(e...,P[e...])
		//   where (q, lhs) = getPredicateLowFuncExp(p)
		var assert Stmt = t.Skip() // unfolded predicate is not relational
		if lowFunc.IsDefined() {
			et := NewErrTrafo(func(e AbstractVerificationError) (AbstractVerificationError, bool) {
				if _, ok := e.(*AssertFailed); ok {
					return NewUnfoldFailed(n, NewSIFUnfoldNotLow(n), false), true
				}
				return nil, false
			})
			fullPerm := func(res ResourceAccess) Exp {
				return NewPermGeCmp(NewCurrentPerm(res, NoPosition, NoInfo, NoTrafos), NewFullPerm(NoPosition, NoInfo, NoTrafos), NoPosition, NoInfo, NoTrafos)
			}
			assert = NewAssert(sifImplies(lhs,
				sifImplies(sifAnd(fullPerm(loc), fullPerm(predicate2)),
					NewFuncApp(lowFunc.Get(), sifBothArgs(t, loc, p1, p2), NoPosition, NoInfo, Bool, NoTrafos))),
				n.Pos(), n.Info(), MakeTrafoPair.Apply(et, n.ErrT()))
		}
		if1 := sifIf(act1, one(n), t.Skip())
		if2 := sifIf(act2, one(NewUnfold(NewPredicateAccessPredicate(predicate2, rt.Some(prime(n.Acc().Perm())), NoPosition, NoInfo, NoTrafos), n.Pos(), n.Info(), n.ErrT())), t.Skip())
		return sifSeqn([]Stmt{assert, if1, if2}, nil)

	// if unfolded predicate is not relational:
	//   fold acc(p(e...),w); fold acc(p'(P[e...]), P[w]); skip
	// otherwise:
	//   fold acc(p(e...),w); fold acc(p'(P[e...]), P[w])
	//   assert lhs ==> q(e...,P[e...]) == True
	// where (q, lhs) = getPredicateLowFuncExp(p)
	case *Fold:
		loc := n.Acc().Loc().(*PredicateAccess)
		if1 := sifIf(act1, one(n), t.Skip())
		if2 := sifIf(act2, one(NewFold(NewPredicateAccessPredicate(
			NewPredicateAccess(sifPrimed(t, loc.Args(), p1, p2), t.PrimedNames().Apply(loc.PredicateName()), NoPosition, NoInfo, NoTrafos),
			rt.Some(prime(n.Acc().Perm())), NoPosition, NoInfo, NoTrafos), n.Pos(), n.Info(), n.ErrT())), t.Skip())
		low := t.GetPredicateLowFuncExp(loc.PredicateName(), ctx, rt.None[rt.Tuple2[Exp, Exp]]())
		lowFunc, lhs := low.F1, low.F2
		var assert Stmt = t.Skip()
		if lowFunc.IsDefined() {
			et := NewErrTrafo(func(e AbstractVerificationError) (AbstractVerificationError, bool) {
				if _, ok := e.(*AssertFailed); ok {
					return NewFoldFailed(n, NewSIFFoldNotLow(n), false), true
				}
				return nil, false
			})
			assert = NewAssert(sifImplies(lhs,
				NewFuncApp(lowFunc.Get(), sifBothArgs(t, loc, p1, p2), n.Pos(), n.Info(), Bool, MakeTrafoPair.Apply(et, n.ErrT()))),
				n.Pos(), n.Info(), MakeTrafoPair.Apply(et, n.ErrT()))
		}
		return sifSeqn([]Stmt{if1, if2, assert}, nil)

	// if a1 { Normal[v] := Normal[e]; ret1 := true }; if a2 { Prime[v] := Prime[e]; ret2 := true }
	case *SIFReturnStmt:
		first, second := translateStmtPartial(n)
		r1 := sifIf(act1, first.(*Seqn), t.Skip())
		r2 := sifIf(act2, second.(*Seqn), t.Skip())
		return sifSeqn([]Stmt{r1, r2, t.IncrementTime(p1, p2)}, nil)

	// if a1 { break1 := true }; if a2 { break2 := true }
	case *SIFBreakStmt:
		return translateAssignment(ctrlVars.Break1r().Get(), sifTrue(), ctrlVars.Break2r().Get(), sifTrue(), n)

	// if a1 { cont1 := true }; if a2 { cont2 := true }
	case *SIFContinueStmt:
		return translateAssignment(ctrlVars.Cont1r().Get(), sifTrue(), ctrlVars.Cont2r().Get(), sifTrue(), n)

	// Nagini specific
	case *SIFTryCatchStmt:
		return x.translateTryCatchStmt(n, ctx)

	// Nagini specific
	case *SIFRaiseStmt:
		var body1, body2 []Stmt
		if n.Assignment().IsDefined() {
			a := n.Assignment().Get()
			body1 = append(body1, sifAssign(normalVar(a.Lhs()), normal(a.Rhs())))
			body2 = append(body2, sifAssign(primeVar(a.Lhs()), prime(a.Rhs())))
		}
		body1 = append(body1, sifAssign(ctrlVars.Except1r().Get(), sifTrue()))
		body2 = append(body2, sifAssign(ctrlVars.Except2r().Get(), sifTrue()))
		return sifSeqn([]Stmt{sifIf(act1, sifSeqn(body1, nil), t.Skip()), sifIf(act2, sifSeqn(body2, nil), t.Skip())}, nil)

	// inhale (a1 && a2) ==> N[e] == P[e]
	case *SIFDeclassifyStmt:
		return NewInhale(sifImplies(sifAnd(act1, act2), sifEq(normal(n.Exp()), prime(n.Exp()))), n.Pos(), n.Info(), n.ErrT())

	// exhale (p1 ==> !except1) && (p2 ==> !except2) // if except vars exist, otherwise skip.
	case *SIFAssertNoException:
		var exp Exp = sifTrue()
		if ctrlVars.Except1r().IsDefined() {
			exp = NewAnd(
				NewImplies(p1, sifNot(ctrlVars.Except1r().Get()), n.Pos(), n.Info(), n.ErrT()),
				NewImplies(p2, sifNot(ctrlVars.Except2r().Get()), n.Pos(), n.Info(), n.ErrT()),
				n.Pos(), n.Info(), n.ErrT())
		}
		return NewExhale(exp, n.Pos(), n.Info(), n.ErrT())
	case *SIFInlinedCallStmt:
		newCtrlVars := t.CreateControlFlowVars(n.Stmts())
		inlinedCtx := ctx.withActs(p1, p2, newCtrlVars)
		return sifSeqn(rt.Append(newCtrlVars.InitAssigns(), t.TranslateStatement(n.Stmts(), inlinedCtx)), rt.Up[Declaration](newCtrlVars.Declarations()))

	case *Goto:
		// goto l (if Config.enableGotoLowEventEncoding)
		// assert [outermostActivationVars] ==> a1 == a2; if (a1 || a2) { goto l }
		if ConfigObj.EnableGotoLowEventEncoding() {
			gotoLowEventTrafo := NewErrTrafo(func(AbstractVerificationError) (AbstractVerificationError, bool) {
				return NewSIFGotoCheckFailed(n, NewSIFGotoNotLowEvent(n), false), true
			}).Plus(NewReTrafo(func(ErrorReason) (ErrorReason, bool) { return NewSIFGotoNotLowEvent(n), true }))
			gotoLowEventErrorPair := MakeTrafoPair.Apply(gotoLowEventTrafo, n.ErrT())
			bothExecutionsReachedMethod := sifAnd(ctx.OutermostActivationVars().F1, ctx.OutermostActivationVars().F2)
			// note that `act1` and `act2` take flags like break or return into account
			equalActivation := sifEq(act1, act2)
			lowEvent := func() *SIFLowEventExp { return NewSIFLowEventExp(NoPosition, NoInfo, NoTrafos) }
			encodedLowEvent := t.TranslateSIFAss(lowEvent(), actCtx(), nil)
			if !rt.Equal(equalActivation, encodedLowEvent) {
				t.ReportError(NewInternal(n, NewInternalReason(n, fmt.Sprintf("We expect that %s is encoded as equality between the activation variables.", rt.Str(lowEvent().PrettyPrint()))), false))
			}
			assertLowEvent := NewAssert(sifImplies(bothExecutionsReachedMethod, equalActivation), n.Pos(), n.Info(), gotoLowEventErrorPair)
			conditionalGoto := NewIf(sifOr(act1, act2), one(n), sifSeqn(nil, nil), n.Pos(), n.Info(), gotoLowEventErrorPair)
			return NewSeqn([]Stmt{assertLowEvent, conditionalGoto}, nil, n.Pos(), n.Info(), gotoLowEventErrorPair)
		}

		// goto l (if !Config.enableGotoLowEventEncoding)
		//  if a1 { l_var := true }; if a2 { l_var' := true }
		if !ConfigObj.EnableExperimentalFeatures() {
			t.ReportError(NewInternal(n, NewFeatureUnsupported(n, "Goto statements are currently not supported."), false))
		}
		varName1 := ctrlVars.LabelNames().Apply(n.Target())
		varName2 := t.PrimedNames().Apply(varName1)
		assign1 := sifIf(act1, one(sifAssign(NewLocalVar(varName1, Bool, NoPosition, NoInfo, NoTrafos), sifTrue())), sifSeqn(nil, nil))
		assign2 := sifIf(act2, one(sifAssign(NewLocalVar(varName2, Bool, NoPosition, NoInfo, NoTrafos), sifTrue())), sifSeqn(nil, nil))
		return sifSeqn([]Stmt{assign1, assign2}, nil)

	case *Label:
		// label l (if !Config.enableGotoLowEventEncoding)
		// if (p1 && !ret1 && !break1 && !cont1 && !except1 && !{L1-l_var}...) { l_var := false }
		// if (p2 && !ret2 && !break2 && !cont2 && !except2 && !{L2-l_var'}...) { l_var' := false }
		if ctrlVars.LabelNames().Contains(n.Name()) && !ConfigObj.EnableGotoLowEventEncoding() { // if label is target of goto
			varName1 := ctrlVars.LabelNames().Apply(n.Name())
			varName2 := t.PrimedNames().Apply(varName1)
			thisAct1 := ctrlVars.ActiveExecNormalExceptLabel(rt.Some(p1), varName1)
			thisAct2 := ctrlVars.ActiveExecPrimeExceptLabel(rt.Some(p2), varName2)
			assign1 := sifIf(thisAct1, one(sifAssign(NewLocalVar(varName1, Bool, NoPosition, NoInfo, NoTrafos), sifFalse())), sifSeqn(nil, nil))
			assign2 := sifIf(thisAct2, one(sifAssign(NewLocalVar(varName2, Bool, NoPosition, NoInfo, NoTrafos), sifFalse())), sifSeqn(nil, nil))
			return sifSeqn([]Stmt{n, assign1, assign2}, nil)
		}
		return n
	case *Refute:
		return NewRefute(t.TranslateSIFAss(n.Exp(), actCtx(), nil), n.Pos(), n.Info(), t.FwTs(n, n))
	}
	panic(rt.NewIllegalArgumentException("unexpected: " + rt.Str(s)))
}

func (x *SIFExtendedTransformerBase) GetNewVar(name string, typ Type) rt.Tuple2[*LocalVarDecl, *LocalVar] {
	newName := NameTransformer.GetUnusedName(name)
	return rt.T2(NewLocalVarDecl(newName, typ, NoPosition, NoInfo, NoTrafos), NewLocalVar(newName, typ, NoPosition, NoInfo, NoTrafos))
}

func (x *SIFExtendedTransformerBase) GetNewBool(name string) rt.Tuple2[*LocalVarDecl, *LocalVar] {
	return x.me().GetNewVar(name, Bool)
}

func (x *SIFExtendedTransformerBase) IsDirectlyRelational(e Exp) bool {
	return !x.me().IsDirectlyUnary(e)
}

func (x *SIFExtendedTransformerBase) IsDirectlyUnary(e Exp) bool {
	return !rt.Exists(e.Iterator(), func(n Node) bool {
		switch f := n.(type) {
		case *SIFLowExp, *SIFLowEventExp, *SIFRelExp:
			return true
		case *DomainFuncApp:
			return sifIsDomainFuncApp(f, "Low") || sifIsDomainFuncApp(f, "LowEvent")
		}
		return false
	})
}

func (x *SIFExtendedTransformerBase) IsRelational(e Exp) bool {
	return !x.me().IsUnary(e)
}

func (x *SIFExtendedTransformerBase) IsUnary(e Exp) bool {
	t := x.me()
	return t.IsDirectlyUnary(e) && !rt.Exists(e.Iterator(), func(n Node) bool {
		pa, ok := n.(*PredicateAccess)
		return ok && t.RelationalPredicates().Contains(t.Program_().FindPredicate(pa.PredicateName())) // is relational
	})
}

// TranslateSIFExp1:
//
//	define Exp1
//
//	Exp1[e] -> p1 && p2 ==> N[e] // if e has low expression
//	Exp1[e] -> N[e]              // otherwise
func (x *SIFExtendedTransformerBase) TranslateSIFExp1(e Exp, p1 Exp, p2 Exp) Exp {
	t := x.me()
	if t.IsDirectlyRelational(e) {
		return NewImplies(sifAnd(p1, p2), SIFExtendedTransformer_TranslateNormal(t, e, p1, p2), e.Pos(), e.Info(), t.FwTs(e, e))
	}
	return SIFExtendedTransformer_TranslateNormal(t, e, p1, p2)
}

// TranslateSIFExp2:
//
//	define Exp2
//
//	Exp2[e] -> true  // if e has low expression
//	Exp2[e] -> P[e]  // otherwise
func (x *SIFExtendedTransformerBase) TranslateSIFExp2(e Exp, p1 Exp, p2 Exp) Exp {
	t := x.me()
	if t.IsDirectlyRelational(e) {
		return NewTrueLit(e.Pos(), NoInfo, t.FwTs(e, e))
	}
	return SIFExtendedTransformer_TranslatePrime(t, e, p1, p2)
}

// TranslateSIFLowExpComparison:
//
//	define Eq
//
//	Eq[low(e)] -> e == P[e] if no comp defined
//	Eq[low(e)] -> comp(e, P[e]) if comp is defined
func (x *SIFExtendedTransformerBase) TranslateSIFLowExpComparison(l *SIFLowExp, p1 Exp, p2 Exp) Exp {
	t := x.me()
	primedExp := SIFExtendedTransformer_TranslatePrime(t, l.Exp(), p1, p2)
	if l.Comparator().IsEmpty() {
		return NewEqCmp(l.Exp(), primedExp, l.Pos(), l.Info(), t.FwTs(l, l))
	}
	str := l.Comparator().Get()
	if df := t.Program_().FindDomainFunctionOptionally(str); df.IsDefined() {
		return DomainFuncAppObj.Apply(df.Get(), []Exp{l.Exp(), primedExp}, l.TypVarMap(), l.Pos(), l.Info(), t.FwTs(l, l))
	}
	if f := t.Program_().FindFunctionOptionally(str); f.IsDefined() {
		return FuncAppObj.Apply(f.Get(), []Exp{l.Exp(), primedExp}, l.Pos(), l.Info(), t.FwTs(l, l))
	}
	panic(rt.NewRuntimeException(fmt.Sprintf("Unknown comparator %s.", str)))
}

// TranslateAssDefault:
//
//	define Default
//
//	Default[e] -> (p1 ==> Exp1[e]) && (p2 ==> Exp2[e])
func (x *SIFExtendedTransformerBase) TranslateAssDefault(e Exp, p1 Exp, p2 Exp) *And {
	t := x.me()
	return NewAnd(NewImplies(p1, t.TranslateSIFExp1(e, p1, p2), e.Pos(), e.Info(), t.FwTs(e, e)),
		NewImplies(p2, t.TranslateSIFExp2(e, p1, p2), e.Pos(), e.Info(), t.FwTs(e, e)), e.Pos(), e.Info(), t.FwTs(e, e))
}

func (x *SIFExtendedTransformerBase) FwTs(t TransformableErrors, node ErrorNode) *Trafos {
	return NewTrafos(t.ErrT().ETransformations(), t.ErrT().RTransformations(), rt.Some(node))
}

// TranslateSIFAss:
//
//	define Assertion
//
//	Assertion[e1 && e2] -> Assertion[e1] && Assertion[e2]
//	Assertion[e1 ==> e2] -> Assertion[e1] ==> Assertion[e2] // if e1 or e2 have a low expression
//	Assertion[e1 ==> e2] -> Default[e] && (Assertion[e1] ==> LowFuncOnly[e2])  // if e2 has relational predicate
//	Assertion[forall x... :: {t...} e] -> forall x..., x'... :: {t...}{P[t]...} Assertion[e] // if e is pure
//	Assertion[forall x... :: {t...} e] -> (p1 ==> Normal[forall ...]) && (p2 ==> Prime[forall ...])
//
//	Assertion[low_event] -> activeExecNoContNormal == activeExecNoContPrime
//	Assertion[low_event with dyn] -> activeExecNoContNormal == activeExecNoContPrime &&
//	                                 (activeExecNoContNormal ==> Normal[dyn] == Prime[dyn])
//
//	Assertion[low_exit] -> (p1 && p2) ==> activeExecNoContNormal == activeExecNoContPrime
//
//	Assertion[low(e)] -> (p1 && p2) ==> Eq[low(e)]
//	Assertion[low(e) with dyn] -> (p1 && p2 && Normal[dyn] == Prime[dyn]) ==> Eq[low(e)] if dci.onlyDynVersion
//	Assertion[low(e) with dyn] -> InEx((p1 && p2 && Normal[dyn] == Prime[dyn]) ==> Eq[low(e)],
//	                                   (p1 && p2) ==> Eq[low(e)]) if !dyn.onlyDynVersion
//	Assertion[Low(e)] -> Assertion[low(e)]
//
//	Assertion[p(e...)] -> Default[p(e..)] // if p is not relational
//	Assertion[p(e...)] -> Default[p(e..)] && (LHS ==> q(e..., Prime[e...]) )
//	  where (q,LHS) = getPredicateLowFuncExp(p)
//	Assertion[p(e...) with dyn] -> Default[p(e..)] && (Normal[dyn] == Prime[dyn] && LHS ==> q(e..., Prime[e...]))
//	  where (q,LHS) = getPredicateLowFuncExp(p) if dyn.onlyDynVersion
//	Assertion[p(e...) with dyn] -> Default[p(e..)] && InEx(Normal[dyn] == Prime[dyn] && LHS ==> q(e..., Prime[e...]),
//	                                                       LHS ==> q(e..., Prime[e...])
//	  where (q,LHS) = getPredicateLowFuncExp(p) if !dyn.onlyDynVersion
//
//	Assertion[p_all_low(e...)] -> (p1 && p2) ==> p_all_low(e...)
//
//	Assertion[unfolding p in e] ->
//	  (p1 && p2) ==> unfolding Normal[p] in unfolding Prime[p] in Assertion[e] // if e has low expr
//
//	Assertion[sif_terminate] -> true
//
//	Assertion[otherwise] -> Default[otherwise]
//
// relAssertCtx is nil by default.
func (x *SIFExtendedTransformerBase) TranslateSIFAss(e Exp, ctx *TranslationContext, relAssertCtx *TranslationContext) Exp {
	t := x.me()
	p1, p2 := ctx.P1(), ctx.P2()
	relCtx := relAssertCtx
	if relCtx == nil {
		relCtx = ctx
	}
	rec := func(e Exp) Exp { return t.TranslateSIFAss(e, ctx, relAssertCtx) }

	// p1 && p2 ==> e
	bothExecutions := func(e Exp, pos Position, info Info, errT ErrorTrafo) Exp {
		return NewImplies(sifAnd(relCtx.P1(), relCtx.P2()), e, pos, info, errT)
	}
	// dynEq is EqCmp(translateNormal(dyn, a1, a2), translatePrime(dyn, a1, a2))()
	dynEq := func(dyn Exp, a1, a2 Exp) Exp {
		return sifEq(SIFExtendedTransformer_TranslateNormal(t, dyn, a1, a2), SIFExtendedTransformer_TranslatePrime(t, dyn, a1, a2))
	}

	switch n := e.(type) {
	case *And:
		return NewAnd(rec(n.Left()), rec(n.Right()), e.Pos(), e.Info(), t.FwTs(e, e))
	case *Implies:
		if !t.IsDirectlyUnary(n) {
			return NewImplies(rec(n.Left()), rec(n.Right()), e.Pos(), e.Info(), t.FwTs(e, e))
		}
		if rt.Exists(n.Right().Iterator(), func(m Node) bool {
			pa, ok := m.(*PredicateAccess)
			return ok && NameTransformer.HasPredLowFunc(t.Program_().FindPredicate(pa.PredicateName())) // is relational
		}) {
			return NewAnd(t.TranslateAssDefault(e, p1, p2),
				sifImplies(rec(n.Left()), t.TranslatePredLowFuncOnly(n.Right(), p1, p2)), e.Pos(), e.Info(), e.ErrT())
		}
	case *Forall:
		if n.IsPure() {
			for _, v := range n.Variables() {
				if t.PrimedNames().Contains(v.Name()) {
					t.PrimedNames().Remove(v.Name()) // TODO CHECK: why is it fine to remove the variables, w/o adding them later
				}
			}
			/*var varEqs: Exp = TrueLit()()
			  val pvars = vars.map { v =>
			    val primeName = getName(v.name)
			    primedNames.update(v.name, primeName)
			    varEqs = And(varEqs, EqCmp(v.localVar, LocalVar(primeName)(v.typ))())()
			    LocalVarDecl(primedNames.get(v.name).get, v.typ)()
			  }*/
			newTriggers := rt.Map1(n.Triggers(), func(tr *Trigger) *Trigger {
				return NewTrigger(sifPrimed(t, tr.Exps(), p1, p2), NoPosition, NoInfo, NoTrafos)
			})
			//val res = Forall(vars ++ pvars, newTriggers, Implies(varEqs, translateSIFAss(exp, p1, p2))(e.pos, e.info, errT = NodeTrafo(e)))(e.pos, e.info, errT = NodeTrafo(e))
			return NewForall(n.Variables(), rt.Concat(n.Triggers(), newTriggers), rec(n.Exp()), e.Pos(), e.Info(), t.FwTs(e, e)).AutoTrigger()
		}
		normal := SIFExtendedTransformer_TranslateNormal(t, n, p1, p2)
		prime := SIFExtendedTransformer_TranslatePrime(t, n, p1, p2)
		return NewAnd(NewImplies(p1, normal, e.Pos(), e.Info(), t.FwTs(e, e)), NewImplies(p2, prime, e.Pos(), e.Info(), t.FwTs(e, e)), e.Pos(), e.Info(), t.FwTs(e, e))
	case *SIFLowEventExp:
		act1 := ctx.CtrlVars().ActiveExecNormal(rt.Some(p1))
		act2 := ctx.CtrlVars().ActiveExecPrime(rt.Some(p2))
		eq := NewEqCmp(act1, act2, e.Pos(), e.Info(), t.FwTs(e, e))
		dynCheckInfo := Info_GetUniqueInfo[*SIFDynCheckInfo](n.Info())
		if dynCheckInfo.IsEmpty() {
			return eq
		}
		return NewAnd(eq, sifImplies(act1, dynEq(dynCheckInfo.Get().DynCheck(), p1, p2)), e.Pos(), e.Info(), t.FwTs(e, e))
	case *SIFLowExitExp:
		act1 := ctx.CtrlVars().ActiveExecNoContNormal(rt.None[Exp]())
		act2 := ctx.CtrlVars().ActiveExecNoContPrime(rt.None[Exp]())
		return NewImplies(sifAnd(relCtx.P1(), relCtx.P2()), NewEqCmp(act1, act2, e.Pos(), e.Info(), t.FwTs(e, e)), e.Pos(), e.Info(), t.FwTs(e, e))
	case *SIFLowExp:
		comparison := t.TranslateSIFLowExpComparison(n, relCtx.P1(), relCtx.P2())
		dynCheckInfo := Info_GetUniqueInfo[*SIFDynCheckInfo](n.Info())
		if dynCheckInfo.IsEmpty() {
			return bothExecutions(comparison, e.Pos(), e.Info(), t.FwTs(n, n))
		}
		dci := dynCheckInfo.Get()
		inhalePart := bothExecutions(sifImplies(dynEq(dci.DynCheck(), relCtx.P1(), relCtx.P2()), comparison), e.Pos(), e.Info(), t.FwTs(n, n))
		if dci.OnlyDynVersion() {
			return inhalePart
		}
		return NewInhaleExhaleExp(inhalePart, bothExecutions(comparison, e.Pos(), e.Info(), t.FwTs(n, n)), n.Pos(), n.Info(), t.FwTs(n, n))
	// for the domain method low, used e.g. for list resource
	case *DomainFuncApp:
		if sifIsDomainFuncApp(n, "Low") {
			return rec(sifLow(rt.Head(n.Args()), n.Pos(), n.Info(), n.ErrT()))
		}
		if sifIsDomainFuncApp(n, "LowEvent") {
			return rec(NewSIFLowEventExp(n.Pos(), n.Info(), n.ErrT()))
		}
	case *PredicateAccessPredicate:
		pred := n.Loc().(*PredicateAccess)
		low := t.GetPredicateLowFuncExp(pred.PredicateName(), ctx, rt.Some(rt.T2(p1, p2)))
		lowFunc, lhs := low.F1, low.F2
		if lowFunc.IsEmpty() {
			return t.TranslateAssDefault(n, p1, p2)
		}
		lowFuncApp := sifImplies(lhs, NewFuncApp(lowFunc.Get(), sifBothArgs(t, pred, p1, p2), n.Pos(), n.Info(), Bool, n.ErrT()))
		var lowPart Exp = lowFuncApp
		if dynCheckInfo := Info_GetUniqueInfo[*SIFDynCheckInfo](n.Info()); dynCheckInfo.IsDefined() {
			dfi := dynCheckInfo.Get()
			inhalePart := NewImplies(dynEq(dfi.DynCheck(), p1, p2), lowFuncApp, e.Pos(), e.Info(), e.ErrT())
			if dfi.OnlyDynVersion() {
				lowPart = inhalePart
			} else {
				lowPart = NewInhaleExhaleExp(inhalePart, lowFuncApp, e.Pos(), e.Info(), e.ErrT())
			}
		}
		return NewAnd(t.TranslateAssDefault(n, p1, p2), lowPart, e.Pos(), e.Info(), t.FwTs(e, e))
	case *Old:
		return NewOld(rec(n.Exp()), n.Pos(), n.Info(), n.ErrT())
	case *FuncApp:
		if NameTransformer.IsPredAllLowFuncName(n.Funcname()) {
			return bothExecutions(e, NoPosition, NoInfo, NoTrafos)
		}
	case *Unfolding:
		if !t.IsDirectlyUnary(n.Body()) {
			return bothExecutions(NewUnfolding(
				SIFExtendedTransformer_TranslateNormal(t, n.Acc(), relCtx.P1(), relCtx.P2()),
				NewUnfolding(SIFExtendedTransformer_TranslatePrime(t, n.Acc(), relCtx.P1(), relCtx.P2()),
					rec(n.Body()), e.Pos(), e.Info(), e.ErrT()), e.Pos(), e.Info(), e.ErrT()),
				e.Pos(), e.Info(), e.ErrT())
		}
	case *SIFTerminatesExp:
		return sifTrue()
	}
	return t.TranslateAssDefault(e, p1, p2)
}

// sifCheckRelEnabled reports r unless experimental features are enabled.
func sifCheckRelEnabled(t SIFExtendedTransformer, r *SIFRelExp) {
	if !ConfigObj.EnableExperimentalFeatures() {
		t.ReportError(NewInternal(r, NewFeatureUnsupported(r, "rel-expressions are an experimental feature and must be explicitly enabled."), false))
	}
}

// sifTranslateRel is `if (i.i == 1) translatePrime(e, p1, p2) else translateNormal(e, p1, p2)` for r = SIFRelExp(e, i).
func sifTranslateRel(t SIFExtendedTransformer, r *SIFRelExp, p1, p2 Exp) Exp {
	sifCheckRelEnabled(t, r)
	if r.I().I().Cmp(big.NewInt(1)) == 0 {
		return SIFExtendedTransformer_TranslatePrime(t, r.Exp(), p1, p2)
	}
	return SIFExtendedTransformer_TranslateNormal(t, r.Exp(), p1, p2)
}

// SIFExtendedTransformer_TranslatePrime is def translatePrime[T <: Exp](e: T, p1: Exp, p2: Exp): T:
//
//	define P
//
//	P[v] -> [P(v)] if v in P
//	P[v] -> [v] if v not in P
//	P[e.f] -> P[e].P(f)
//	P[f(e...)] -> FR[f(e...)] if f in FR
//	P[f(e...)] -> P(f)(P[e...]) if f in P
//	P[MayJoin(e...)] -> MayJoinP(P[e...])
//	P[p(e...)] -> P(p)(P[e...])
//
//	P[Low(e...)] -> true
//	P[low(e)] -> p1 && p2 ==> Eq[low(e)]
func SIFExtendedTransformer_TranslatePrime[T Exp](self SIFExtendedTransformer, e T, p1 Exp, p2 Exp) T {
	names := self.PrimedNames()
	return any(e.Transform(func(n Node) (Node, bool) {
		switch v := n.(type) {
		case *LocalVarDecl:
			if names.Contains(v.Name()) {
				return NewLocalVarDecl(names.Apply(v.Name()), v.Typ(), v.Pos(), v.Info(), self.FwTs(v, v)), true
			}
		case *LocalVar:
			if names.Contains(v.Name()) {
				return NewLocalVar(names.Apply(v.Name()), v.Typ(), v.Pos(), v.Info(), self.FwTs(v, v)), true
			}
			return v, true
		case *FieldAccess:
			return NewFieldAccess(SIFExtendedTransformer_TranslatePrime(self, v.Rcv(), p1, p2), self.NewFields().Apply(v.Field().Name()), e.Pos(), e.Info(), self.FwTs(v, v)), true
		case *FuncApp:
			if replacement := ConfigObj.PrimedFuncAppReplacements().Get(v.Funcname()); replacement.IsDefined() {
				return replacement.Get()(v, p1, p2), true
			}
			if names.Contains(v.Funcname()) {
				return NewFuncApp(names.Apply(v.Funcname()), sifPrimed(self, v.Args(), p1, p2), v.Pos(), v.Info(), v.Typ(), self.FwTs(v, v)), true
			}
		case *DomainFuncApp:
			if names.Contains(v.Funcname()) {
				return NewDomainFuncApp(names.Apply(v.Funcname()), sifPrimed(self, v.Args(), p1, p2), v.TypVarMap(), v.Pos(), v.Info(), v.Typ(), v.DomainName(), self.FwTs(v, v)), true
			}
			if sifIsDomainFuncApp(v, "Low") || sifIsDomainFuncApp(v, "LowEvent") {
				return sifTrue(), true
			}
		case *PredicateAccess:
			if v.PredicateName() == "MayJoin" && ConfigObj.EnableNaginiSpecificFeatures() {
				return NewPredicateAccess(sifPrimed(self, v.Args(), p1, p2), "MayJoinP", v.Pos(), v.Info(), self.FwTs(v, v)), true
			}
			return NewPredicateAccess(sifPrimed(self, v.Args(), p1, p2), names.Apply(v.PredicateName()), v.Pos(), v.Info(), self.FwTs(v, v)), true
		case *PredicateInstance:
			return NewPredicateInstance(names.Apply(v.P()), sifPrimed(self, v.Args(), p1, p2), e.Pos(), e.Info(), self.FwTs(v, v)), true
		case *SIFLowExp:
			return NewImplies(sifAnd(p1, p2), self.TranslateSIFLowExpComparison(v, p1, p2), NoPosition, NoInfo, self.FwTs(v, v)), true
		case *SIFRelExp:
			return sifTranslateRel(self, v, p1, p2), true
		case *ForPerm:
			return NewForPerm(v.Variables(), self.TranslateResourceAccess(v.Resource()),
				SIFExtendedTransformer_TranslatePrime(self, v.Body(), p1, p2), v.Pos(), v.Info(), self.FwTs(v, v)), true
		}
		return nil, false
	}, Traverse.Innermost())).(T)
}

// SIFExtendedTransformer_TranslateNormal is def translateNormal[T <: Exp](e: T, p1: Exp, p2: Exp): T:
//
//	define N
//
//	N[Low(e)] -> p1 && p2 ==> Eq[e]
//	N[low(e)] -> p1 && p2 ==> Eq[e]
//	N[LowEvent] -> p1 && p2
//	N[lowEvent] -> p1 && p2
//	N[Rel(e, 1)] -> P[e]
//	N[Rel(e, i)] && i != 1 -> N[e]
func SIFExtendedTransformer_TranslateNormal[T Exp](self SIFExtendedTransformer, e T, p1 Exp, p2 Exp) T {
	return any(e.Transform(func(n Node) (Node, bool) {
		switch v := n.(type) {
		case *SIFLowExp:
			return NewImplies(sifAnd(p1, p2), self.TranslateSIFLowExpComparison(v, p1, p2), NoPosition, NoInfo, self.FwTs(v, v)), true
		case *SIFLowEventExp:
			return sifAnd(p1, p2), true
		case *SIFRelExp:
			return sifTranslateRel(self, v, p1, p2), true
		case *DomainFuncApp:
			if sifIsDomainFuncApp(v, "Low") {
				return sifImplies(sifAnd(p1, p2), self.TranslateSIFLowExpComparison(sifLow(rt.Head(v.Args()), NoPosition, NoInfo, NoTrafos), p1, p2)), true
			}
			if sifIsDomainFuncApp(v, "LowEvent") {
				return sifAnd(p1, p2), true
			}
		}
		return nil, false
	}, Traverse.Innermost())).(T)
}

// TranslateToUnary translates an expression getting rid of all the relational parts.
//
//	define Unary
//
//	Unary[low(e)] -> true
//	Unary[Low(e)] -> true
//	Unary[lowEvent] -> true
//	Unary[LowEvent] -> true
func (x *SIFExtendedTransformerBase) TranslateToUnary(e Exp) Exp {
	transformed := e.Transform(func(n Node) (Node, bool) {
		switch v := n.(type) {
		case *SIFLowExp, *SIFLowEventExp:
			return sifTrue(), true
		case *DomainFuncApp:
			if sifIsDomainFuncApp(v, "Low") || sifIsDomainFuncApp(v, "LowEvent") {
				return sifTrue(), true
			}
		}
		return nil, false
	}, Traverse.Innermost()).(Exp)
	return Simplifier.Simplify(transformed, false)
}

// sifBothHold is And(translateNormal(left, null, null), translatePrime(left, null, null))().
func sifBothHold(t SIFExtendedTransformer, left Exp) *And {
	return sifAnd(SIFExtendedTransformer_TranslateNormal(t, left, nil, nil), SIFExtendedTransformer_TranslatePrime(t, left, nil, nil))
}

// TranslatePredLowFuncBody translates only the relational parts of an expression. All unary parts are translated to True.
// The result is the translation of the relational parts of `e`.
//
//	define LowBody
//
//	LowBody[low(e)] -> Eq[low(e)]
//	LowBody[p(e...)] -> LowInstance[p(e...)]
//	LowBody[x && y] -> LowBody[x] && LowBody[y]
//	LowBody[x || y] -> LowBody[x] || LowBody[y]
//	LowBody[x ==> y] -> N[x] && P[x] ==> LowBody[y]
//	LowBody[otherwise] -> true
//
//	define LowInstance
//
//	LowInstance[p(e...)] = predLowFunc(p)(e..., P[e...])
func (x *SIFExtendedTransformerBase) TranslatePredLowFuncBody(e Exp) Exp {
	t := x.me()
	var translated Exp
	switch n := e.(type) {
	case *SIFLowExp:
		translated = t.TranslateSIFLowExpComparison(n, nil, nil)
	case *PredicateAccessPredicate:
		loc := n.Loc().(*PredicateAccess)
		lowFName := NameTransformer.GetPredLowFuncName2(loc.PredicateName())
		translated = NewFuncApp(lowFName, sifBothArgs(t, loc, nil, nil), n.Pos(), NoInfo, Bool, n.ErrT())
	case *And:
		translated = NewAnd(t.TranslatePredLowFuncBody(n.Left()), t.TranslatePredLowFuncBody(n.Right()), n.Pos(), n.Info(), n.ErrT())
	case *Or:
		translated = NewOr(t.TranslatePredLowFuncBody(n.Left()), t.TranslatePredLowFuncBody(n.Right()), n.Pos(), n.Info(), n.ErrT())
	case *Implies:
		translated = NewImplies(sifBothHold(t, n.Left()), t.TranslatePredLowFuncBody(n.Right()), n.Pos(), n.Info(), n.ErrT())
	default:
		translated = sifTrue()
	}
	return Simplifier.Simplify(translated, false)
}

// TranslatePredAllLowFuncBody:
//
//	define AllLowBody
//
//	AllLowBody[e.f] -> e == P[e]
//	AllLowBody[p(e...)] -> AllLowInstance[p(e...)]
//	AllLowBody[x && y] -> AllLowBody[x] && AllLowBody[y]
//	AllLowBody[x || y] -> AllLowBody[x] || AllLowBody[y]
//	AllLowBody[x ==> y] -> N[x] && P[x] ==> AllLowBody[y]
//	AllLowBody[otherwise] -> true
//
//	define AllLowInstance
//
//	AllLowInstance[p(e...)] = predAllLowFunc(p)(e..., P[e...])
func (x *SIFExtendedTransformerBase) TranslatePredAllLowFuncBody(e Exp) Exp {
	t := x.me()
	var translated Exp
	switch n := e.(type) {
	case *FieldAccessPredicate:
		loc := n.Loc().(*FieldAccess)
		translated = sifEq(loc, SIFExtendedTransformer_TranslatePrime(t, loc, nil, nil))
	case *PredicateAccessPredicate:
		loc := n.Loc().(*PredicateAccess)
		translated = NewFuncApp(NameTransformer.GetPredAllLowFuncName2(loc.PredicateName()), sifBothArgs(t, loc, nil, nil), n.Pos(), n.Info(), Bool, n.ErrT())
	case *And:
		translated = NewAnd(t.TranslatePredAllLowFuncBody(n.Left()), t.TranslatePredAllLowFuncBody(n.Right()), n.Pos(), n.Info(), n.ErrT())
	case *Or:
		translated = NewOr(t.TranslatePredAllLowFuncBody(n.Left()), t.TranslatePredAllLowFuncBody(n.Right()), n.Pos(), n.Info(), n.ErrT())
	case *Implies:
		translated = NewImplies(sifBothHold(t, n.Left()), t.TranslatePredAllLowFuncBody(n.Right()), n.Pos(), n.Info(), n.ErrT())
	default:
		translated = sifTrue()
	}
	return Simplifier.Simplify(translated, false)
}

// TranslatePredLowFuncOnly:
//
//	define LowFuncOnly
//
//	LowFuncOnly[p(e...)] -> p1 && p2 ==> LowInstance[p(e...)]
//	LowFuncOnly[e1 && e2] -> LowFuncOnly[e1] && LowFuncOnly[e2]
//	LowFuncOnly[e1 || e2] -> LowFuncOnly[e1] || LowFuncOnly[e2]
//	LowFuncOnly[e1 ==> e2] -> P[e1] ==> LowFuncOnly[e2]
//	LowFuncOnly[otherwise] -> true
func (x *SIFExtendedTransformerBase) TranslatePredLowFuncOnly(e Exp, p1 Exp, p2 Exp) Exp {
	t := x.me()
	var translated Exp
	switch n := e.(type) {
	case *PredicateAccessPredicate:
		p := n.Loc().(*PredicateAccess)
		pred := t.Program_().FindPredicate(p.PredicateName())
		if NameTransformer.HasPredLowFunc(pred) {
			translated = NewFuncApp(NameTransformer.GetPredLowFuncName(pred), sifBothArgs(t, p, p1, p2), e.Pos(), e.Info(), Bool, e.ErrT())
		} else {
			translated = sifTrue()
		}
	case *And:
		translated = NewAnd(t.TranslatePredLowFuncOnly(n.Left(), p1, p2), t.TranslatePredLowFuncOnly(n.Right(), p1, p2), n.Pos(), n.Info(), n.ErrT())
	case *Or:
		translated = NewOr(t.TranslatePredLowFuncOnly(n.Left(), p1, p2), t.TranslatePredLowFuncOnly(n.Right(), p1, p2), n.Pos(), n.Info(), n.ErrT())
	case *Implies:
		translated = NewImplies(sifBothHold(t, n.Left()), t.TranslatePredLowFuncOnly(n.Right(), p1, p2), n.Pos(), n.Info(), n.ErrT())
	default:
		translated = sifTrue()
	}
	return Simplifier.Simplify(translated, false)
}

func (x *SIFExtendedTransformerBase) TranslateResourceAccess(ra ResourceAccess) ResourceAccess {
	t := x.me()
	switch r := ra.(type) {
	case *FieldAccess:
		newField := t.NewFields().GetOrElse(r.Field().Name(), func() *Field { return r.Field() })
		return NewFieldAccess(r.Rcv(), newField, ra.Pos(), ra.Info(), ra.ErrT())
	case *PredicateAccess:
		primedName := t.PrimedNames().GetOrElse(r.PredicateName(), func() string { return r.PredicateName() })
		return NewPredicateAccess(r.Args(), primedName, ra.Pos(), ra.Info(), ra.ErrT())
	}
	panic(rt.NewRuntimeException("Unsupported"))
}

// GetPredicateLowFunction returns predAllLowFunc(predName) if `m` is either all low or preserves low.
// Otherwise, returns predLowFunc(predName).
func (x *SIFExtendedTransformerBase) GetPredicateLowFunction(predName string, m *Method) rt.Option[string] {
	t := x.me()
	pred := t.Program_().FindPredicate(predName)
	if NameTransformer.HasPredAllLowFunc(pred) || t.PreservesLowMethods().Contains(m.Name()) {
		return rt.Some(NameTransformer.GetPredAllLowFuncName(pred))
	} else if NameTransformer.HasPredLowFunc(pred) {
		return rt.Some(NameTransformer.GetPredLowFuncName(pred))
	}
	return rt.None[string]()
}

// GetPredicateLowFuncExp:
//
//	define LowFuncExp
//
//	LowFuncExp[p] -> (None, true) if p is not relational
//	LowFuncExp[p] -> (getPredicateLowFunction(p), activeExecNormal && activeExecPrime) // if m does not preserve low
//	LowFuncExp[p] ->
//	  (getPredicateLowFunction(p), activeExecNormal && activeExecPrime && Assertion[AllVarsAndStateLow[m.Pre]])
//	  // if m preserves low
//
// acts is None by default.
func (x *SIFExtendedTransformerBase) GetPredicateLowFuncExp(predName string, ctx *TranslationContext, acts rt.Option[rt.Tuple2[Exp, Exp]]) rt.Tuple2[rt.Option[string], Exp] {
	t := x.me()
	m := ctx.CurrentMethod()
	lowFunc := t.GetPredicateLowFunction(predName, m)
	if lowFunc.IsEmpty() {
		return rt.T2[rt.Option[string], Exp](rt.None[string](), sifTrue())
	}
	both := acts.GetOrElse(func() rt.Tuple2[Exp, Exp] {
		return rt.T2(ctx.CtrlVars().ActiveExecNormal(rt.Some(ctx.P1())), ctx.CtrlVars().ActiveExecPrime(rt.Some(ctx.P2())))
	})
	lhs := sifAnd(both.F1, both.F2)
	if t.PreservesLowMethods().Contains(m.Name()) {
		allStateLow := t.TranslateSIFAss(t.AllVarsAndStateLow(m, sifFormals(m.FormalArgs()), !ctx.TranslatingPrecond(), m.Pres()), ctx, nil)
		lhs = sifAnd(lhs, allStateLow)
	}
	return rt.T2[rt.Option[string], Exp](lowFunc, lhs)
}

func (x *SIFExtendedTransformerBase) SimplifyConditions(in []Exp) []Exp {
	simplified := rt.Map1(in, func(e Exp) Exp {
		return e.Transform(func(n Node) (Node, bool) {
			if s, ok := n.(Exp); ok && s.IsPure() {
				return Simplifier.Simplify(s, false), true
			}
			return nil, false
		}, Traverse.Innermost()).(Exp)
	})
	return rt.Filter(simplified, func(e Exp) bool { _, isTrue := e.(*TrueLit); return !isTrue })
}

func (x *SIFExtendedTransformerBase) FlattenSeqn(in *Seqn) *Seqn {
	t := x.me()
	newDecls := in.ScopedDecls()
	newSS := rt.FlatMap(in.Ss(), func(s Stmt) []Stmt {
		if inner, ok := s.(*Seqn); ok {
			innerFlat := t.FlattenSeqn(inner)
			newDecls = rt.Concat(newDecls, innerFlat.ScopedDecls())
			return innerFlat.Ss()
		}
		return []Stmt{s}
	})
	return NewSeqn(newSS, newDecls, in.Pos(), in.Info(), in.ErrT())
}

func (x *SIFExtendedTransformerBase) BigAnd(it []Exp, pos Position, info Info, errT ErrorTrafo) Exp {
	if len(it) == 0 {
		return NewTrueLit(pos, info, errT)
	}
	return rt.FoldLeft(it[1:], it[0], func(accum, elem Exp) Exp { return NewAnd(accum, elem, pos, info, errT) })
}

// TranslationContext is the case class TranslationContext(p1, p2, ctrlVars, currentMethod, outermostActivationVars, translatingPrecond = false).
type TranslationContext struct {
	p1            Exp
	p2            Exp
	ctrlVars      *MethodControlFlowVars
	currentMethod *Method
	// activation variables at the method level; `outermostActivationVars._1` and `outermostActivationVars._2` are typically subexpressions of `p1` and `p2`, resp.
	outermostActivationVars rt.Tuple2[Exp, Exp]
	translatingPrecond      bool
}

func NewTranslationContext(p1 Exp, p2 Exp, ctrlVars *MethodControlFlowVars, currentMethod *Method, outermostActivationVars rt.Tuple2[Exp, Exp], translatingPrecond bool) *TranslationContext {
	return &TranslationContext{p1: p1, p2: p2, ctrlVars: ctrlVars, currentMethod: currentMethod, outermostActivationVars: outermostActivationVars, translatingPrecond: translatingPrecond}
}

// withActs is `ctx.copy(p1 = p1, p2 = p2, ctrlVars = ctrlVars)`.
func (c *TranslationContext) withActs(p1, p2 Exp, ctrlVars *MethodControlFlowVars) *TranslationContext {
	return NewTranslationContext(p1, p2, ctrlVars, c.currentMethod, c.outermostActivationVars, c.translatingPrecond)
}
func (c *TranslationContext) P1() Exp                          { return c.p1 }
func (c *TranslationContext) P2() Exp                          { return c.p2 }
func (c *TranslationContext) CtrlVars() *MethodControlFlowVars { return c.ctrlVars }
func (c *TranslationContext) CurrentMethod() *Method           { return c.currentMethod }
func (c *TranslationContext) OutermostActivationVars() rt.Tuple2[Exp, Exp] {
	return c.outermostActivationVars
}
func (c *TranslationContext) TranslatingPrecond() bool { return c.translatingPrecond }
func (*TranslationContext) ProductPrefix() string      { return "TranslationContext" }
func (c *TranslationContext) ProductElements() []any {
	return []any{c.p1, c.p2, c.ctrlVars, c.currentMethod, c.outermostActivationVars, c.translatingPrecond}
}

// MethodControlFlowVars is the class MethodControlFlowVars(hasRet, hasBreak, hasCont, hasExcept, labels).
// `labels` are all the targets of gotos in a method
type MethodControlFlowVars struct {
	// TODO REM: do not keep everything twice
	ret1d, ret2d, break1d, break2d, cont1d, cont2d, except1d, except2d rt.Option[*LocalVarDecl]
	ret1r, ret2r, break1r, break2r, cont1r, cont2r, except1r, except2r rt.Option[*LocalVar]

	labelRefs1  *rt.Buffer[*LocalVar]
	labelDecls1 *rt.Buffer[*LocalVarDecl]
	labelRefs2  *rt.Buffer[*LocalVar]
	labelDecls2 *rt.Buffer[*LocalVarDecl]
	labelNames  *rt.MutMap[string, string]
}

func NewMethodControlFlowVars(hasRet bool, hasBreak bool, hasCont bool, hasExcept bool, labels rt.Set[*Label]) *MethodControlFlowVars {
	t := SIFExtendedTransformerObj.me()
	c := &MethodControlFlowVars{
		labelRefs1:  rt.NewBuffer[*LocalVar](),
		labelDecls1: rt.NewBuffer[*LocalVarDecl](),
		labelRefs2:  rt.NewBuffer[*LocalVar](),
		labelDecls2: rt.NewBuffer[*LocalVarDecl](),
		labelNames:  rt.NewMutMap[string, string](),
	}
	newBool := func(name string) (rt.Option[*LocalVarDecl], rt.Option[*LocalVar]) {
		b := t.GetNewBool(name)
		return rt.Some(b.F1), rt.Some(b.F2)
	}
	if hasRet {
		c.ret1d, c.ret1r = newBool("ret1")
		c.ret2d, c.ret2r = newBool("ret2")
	}
	if hasBreak {
		c.break1d, c.break1r = newBool("break1")
		c.break2d, c.break2r = newBool("break2")
	}
	if hasCont {
		c.cont1d, c.cont1r = newBool("cont1")
		c.cont2d, c.cont2r = newBool("cont2")
	}
	if hasExcept {
		c.except1d, c.except1r = newBool("except1")
		c.except2d, c.except2r = newBool("except2")
	}
	if hasRet {
		t.PrimedNames().Put(c.ret1r.Get().Name(), c.ret2r.Get().Name())
	}
	if hasBreak {
		t.PrimedNames().Put(c.break1r.Get().Name(), c.break2r.Get().Name())
	}
	if hasCont {
		t.PrimedNames().Put(c.cont1r.Get().Name(), c.cont2r.Get().Name())
	}
	if hasExcept {
		t.PrimedNames().Put(c.except1r.Get().Name(), c.except2r.Get().Name())
	}
	if !ConfigObj.EnableGotoLowEventEncoding() {
		for _, label := range labels.ToSeq() {
			t1 := t.GetNewBool(label.Name() + "1")
			c.labelRefs1.Append(t1.F2)
			c.labelDecls1.Append(t1.F1)
			c.labelNames.Put(label.Name(), t1.F2.Name())
			t2 := t.GetNewBool(label.Name() + "2")
			c.labelRefs2.Append(t2.F2)
			c.labelDecls2.Append(t2.F1)
			t.PrimedNames().Put(t1.F2.Name(), t2.F2.Name())
		}
	}
	return c
}

func (c *MethodControlFlowVars) Ret1d() rt.Option[*LocalVarDecl] { return c.ret1d }
func (c *MethodControlFlowVars) SetRet1d(v rt.Option[*LocalVarDecl]) { c.ret1d = v }
func (c *MethodControlFlowVars) Ret2d() rt.Option[*LocalVarDecl] { return c.ret2d }
func (c *MethodControlFlowVars) SetRet2d(v rt.Option[*LocalVarDecl]) { c.ret2d = v }
func (c *MethodControlFlowVars) Break1d() rt.Option[*LocalVarDecl] { return c.break1d }
func (c *MethodControlFlowVars) SetBreak1d(v rt.Option[*LocalVarDecl]) { c.break1d = v }
func (c *MethodControlFlowVars) Break2d() rt.Option[*LocalVarDecl] { return c.break2d }
func (c *MethodControlFlowVars) SetBreak2d(v rt.Option[*LocalVarDecl]) { c.break2d = v }
func (c *MethodControlFlowVars) Cont1d() rt.Option[*LocalVarDecl] { return c.cont1d }
func (c *MethodControlFlowVars) SetCont1d(v rt.Option[*LocalVarDecl]) { c.cont1d = v }
func (c *MethodControlFlowVars) Cont2d() rt.Option[*LocalVarDecl] { return c.cont2d }
func (c *MethodControlFlowVars) SetCont2d(v rt.Option[*LocalVarDecl]) { c.cont2d = v }
func (c *MethodControlFlowVars) Except1d() rt.Option[*LocalVarDecl] { return c.except1d }
func (c *MethodControlFlowVars) SetExcept1d(v rt.Option[*LocalVarDecl]) { c.except1d = v }
func (c *MethodControlFlowVars) Except2d() rt.Option[*LocalVarDecl] { return c.except2d }
func (c *MethodControlFlowVars) SetExcept2d(v rt.Option[*LocalVarDecl]) { c.except2d = v }
func (c *MethodControlFlowVars) Ret1r() rt.Option[*LocalVar] { return c.ret1r }
func (c *MethodControlFlowVars) SetRet1r(v rt.Option[*LocalVar]) { c.ret1r = v }
func (c *MethodControlFlowVars) Ret2r() rt.Option[*LocalVar] { return c.ret2r }
func (c *MethodControlFlowVars) SetRet2r(v rt.Option[*LocalVar]) { c.ret2r = v }
func (c *MethodControlFlowVars) Break1r() rt.Option[*LocalVar] { return c.break1r }
func (c *MethodControlFlowVars) SetBreak1r(v rt.Option[*LocalVar]) { c.break1r = v }
func (c *MethodControlFlowVars) Break2r() rt.Option[*LocalVar] { return c.break2r }
func (c *MethodControlFlowVars) SetBreak2r(v rt.Option[*LocalVar]) { c.break2r = v }
func (c *MethodControlFlowVars) Cont1r() rt.Option[*LocalVar] { return c.cont1r }
func (c *MethodControlFlowVars) SetCont1r(v rt.Option[*LocalVar]) { c.cont1r = v }
func (c *MethodControlFlowVars) Cont2r() rt.Option[*LocalVar] { return c.cont2r }
func (c *MethodControlFlowVars) SetCont2r(v rt.Option[*LocalVar]) { c.cont2r = v }
func (c *MethodControlFlowVars) Except1r() rt.Option[*LocalVar] { return c.except1r }
func (c *MethodControlFlowVars) SetExcept1r(v rt.Option[*LocalVar]) { c.except1r = v }
func (c *MethodControlFlowVars) Except2r() rt.Option[*LocalVar] { return c.except2r }
func (c *MethodControlFlowVars) SetExcept2r(v rt.Option[*LocalVar]) { c.except2r = v }
func (c *MethodControlFlowVars) LabelRefs1() *rt.Buffer[*LocalVar]      { return c.labelRefs1 }
func (c *MethodControlFlowVars) LabelDecls1() *rt.Buffer[*LocalVarDecl] { return c.labelDecls1 }
func (c *MethodControlFlowVars) LabelRefs2() *rt.Buffer[*LocalVar]      { return c.labelRefs2 }
func (c *MethodControlFlowVars) LabelDecls2() *rt.Buffer[*LocalVarDecl] { return c.labelDecls2 }
func (c *MethodControlFlowVars) LabelNames() *rt.MutMap[string, string] { return c.labelNames }

func (c *MethodControlFlowVars) Declarations() []*LocalVarDecl {
	return rt.Concat(
		rt.FlattenOptions([]rt.Option[*LocalVarDecl]{c.ret1d, c.ret2d, c.break1d, c.break2d, c.cont1d, c.cont2d, c.except1d, c.except2d}),
		c.labelDecls1.ToSeq(), c.labelDecls2.ToSeq())
}

func (c *MethodControlFlowVars) InitAssigns() []Stmt {
	vars := rt.Concat(
		sifDefined(c.ret1r, c.ret2r, c.break1r, c.break2r, c.cont1r, c.cont2r, c.except1r, c.except2r),
		c.labelRefs1.ToSeq(), c.labelRefs2.ToSeq())
	return rt.Map1(vars, func(v *LocalVar) Stmt { return sifAssign(v, sifFalse()) })
}

// activeExecHelper: p && !s1 && ... && !sn
func (c *MethodControlFlowVars) activeExecHelper(p rt.Option[Exp], s []*LocalVar) Exp {
	negated := rt.Map1(s, func(v *LocalVar) Exp { return sifNot(v) })
	return SIFExtendedTransformerObj.me().BigAnd(rt.Concat(p.ToSeq(), negated), NoPosition, NoInfo, NoTrafos)
}

// sifOtherLabels is `refs.filter(v => !v.name.equals(name))`.
func sifOtherLabels(refs *rt.Buffer[*LocalVar], name string) []*LocalVar {
	return rt.Filter(refs.ToSeq(), func(v *LocalVar) bool { return v.Name() != name })
}

// ActiveExecNormalExceptLabel: p1 && !ret1 && !break1 && !cont1 && !except1 && !L1... where L are all labels not equal to `labelName`
func (c *MethodControlFlowVars) ActiveExecNormalExceptLabel(p1 rt.Option[Exp], labelName string) Exp {
	return c.activeExecHelper(p1, rt.Concat(sifDefined(c.ret1r, c.break1r, c.cont1r, c.except1r), sifOtherLabels(c.labelRefs1, labelName)))
}

// ActiveExecPrimeExceptLabel: p2 && !ret2 && !break2 && !cont2 && !except2 && !L2... where L are all labels not equal to `labelName`
func (c *MethodControlFlowVars) ActiveExecPrimeExceptLabel(p2 rt.Option[Exp], labelNamePrime string) Exp {
	return c.activeExecHelper(p2, rt.Concat(sifDefined(c.ret2r, c.break2r, c.cont2r, c.except2r), sifOtherLabels(c.labelRefs2, labelNamePrime)))
}

// ActiveExecNormal: p1 && !ret1 && !break1 && !cont1 && !except1 && !L1... where L are all labels
func (c *MethodControlFlowVars) ActiveExecNormal(p1 rt.Option[Exp]) Exp {
	return c.activeExecHelper(p1, rt.Concat(sifDefined(c.ret1r, c.break1r, c.cont1r, c.except1r), c.labelRefs1.ToSeq()))
}

// ActiveExecPrime: p2 && !ret2 && !break2 && !cont2 && !except2 && !L2... where L are all labels
func (c *MethodControlFlowVars) ActiveExecPrime(p2 rt.Option[Exp]) Exp {
	return c.activeExecHelper(p2, rt.Concat(sifDefined(c.ret2r, c.break2r, c.cont2r, c.except2r), c.labelRefs2.ToSeq()))
}

// ActiveExecNoContNormal: p1 && !ret1 && !break1 && !except1 && !L1... where L are all labels
func (c *MethodControlFlowVars) ActiveExecNoContNormal(p1 rt.Option[Exp]) Exp {
	return c.activeExecHelper(p1, rt.Concat(sifDefined(c.ret1r, c.break1r, c.except1r), c.labelRefs1.ToSeq()))
}

// ActiveExecNoContPrime: p2 && !ret2 && !break2 && !except2 && !L2... where L are all labels
func (c *MethodControlFlowVars) ActiveExecNoContPrime(p2 rt.Option[Exp]) Exp {
	return c.activeExecHelper(p2, rt.Concat(sifDefined(c.ret2r, c.break2r, c.except2r), c.labelRefs2.ToSeq()))
}

// EmptyControlFlowVarsT is the object EmptyControlFlowVars.
type EmptyControlFlowVarsT struct{ _ byte }

var EmptyControlFlowVars = &EmptyControlFlowVarsT{}

func (*EmptyControlFlowVarsT) Apply() *MethodControlFlowVars {
	return NewMethodControlFlowVars(false, false, false, false, rt.SetOf[*Label]())
}
