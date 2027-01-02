// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/Statement.scala

package silver

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// --- Statements

// Stmt is a common trait for statements.
type Stmt interface {
	Hashable
	Is_Stmt()
	Infoed
	Positioned
	TransformableErrors
	// ToCfg returns a control flow graph that corresponds to this statement.
	ToCfg(simplify bool, detect bool) *SilverCfg
	// UndeclLocalVars returns a list of all undeclared local variables contained in this statement and
	// throws an exception if the same variable is used with different types.
	UndeclLocalVars() []*LocalVar
	// WrittenVars computes all local variables that are written to in this statement.
	WrittenVars() []*LocalVar
}

// StmtBase holds the constructor parameters of the second parameter list of Stmt (pos, info, errT)
// and the behaviour shared by all statements.
type StmtBase struct {
	HashableBase
	pos  Position
	info Info
	errT ErrorTrafo
}

func (*StmtBase) Is_Stmt() {}

func (b *StmtBase) Pos() Position    { return b.pos }
func (b *StmtBase) Info() Info       { return b.info }
func (b *StmtBase) ErrT() ErrorTrafo { return b.errT }

func (*StmtBase) Is_TransformableErrors() {}

func (b *StmtBase) TransformError(e AbstractVerificationError) AbstractVerificationError {
	return TransformableErrors_TransformError(b.Self().(TransformableErrors), e)
}

func (b *StmtBase) TransformReason(e ErrorReason) ErrorReason {
	return TransformableErrors_TransformReason(b.Self().(TransformableErrors), e)
}

func (b *StmtBase) TransformNode(n ErrorNode) ErrorNode {
	return TransformableErrors_TransformNode(b.Self().(TransformableErrors), n)
}

func (b *StmtBase) ToCfg(simplify bool, detect bool) *SilverCfg {
	return CfgGenerator.StatementToCfg(b.Self().(Stmt), simplify, detect)
}

func (b *StmtBase) UndeclLocalVars() []*LocalVar {
	return Statements.UndeclLocalVars(b.Self().(Stmt))
}

func (b *StmtBase) WrittenVars() []*LocalVar {
	return Statements.WrittenVars(b.Self().(Stmt))
}

func (b *StmtBase) GetMetadata() []any { return []any{b.pos, b.info, b.errT} }

// statement_errIf returns the single consistency error for a failed check, and no errors otherwise.
// It stands for the Scala idiom: if (cond) Seq(ConsistencyError(msg, pos)) else Seq().
func statement_errIf(failed bool, msg string, pos Position) []*ConsistencyError {
	if failed {
		return []*ConsistencyError{NewConsistencyError(msg, pos)}
	}
	return nil
}

// statement_errIfMsg is statement_errIf for an interpolated message, which Scala builds only when the check fails.
func statement_errIfMsg(failed bool, msg func() string, pos Position) []*ConsistencyError {
	if failed {
		return []*ConsistencyError{NewConsistencyError(msg(), pos)}
	}
	return nil
}

// NewStmt is a statement that creates a new object and assigns it to a local variable.
type NewStmt struct {
 sourceNewStmtList *sourceNewStmtListOwner
	StmtBase
	lhs    *LocalVar
	fields []*Field
	check  rt.Lazy[[]*ConsistencyError]
}

func NewNewStmt(lhs *LocalVar, fields []*Field, pos Position, info Info, errT ErrorTrafo) *NewStmt {
	x := &NewStmt{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, lhs: lhs, fields: fields}
	x.InitSelf(x)
	return x
}
func (x *NewStmt) Lhs() *LocalVar   { return x.lhs }
func (x *NewStmt) Fields() []*Field { return x.fields }
func (x *NewStmt) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
			statement_errIfMsg(!Ref.IsSubtype2(x.lhs), func() string { return fmt.Sprintf("Left-hand side of New statement must be Ref type, but found %s", rt.Str(x.lhs.Typ())) }, x.lhs.Pos()),
		)
	})
}
func (*NewStmt) ProductPrefix() string    { return "NewStmt" }
func (x *NewStmt) ProductElements() []any { return []any{x.lhs, x.fields} }
func (*NewStmt) ConstructFrom(args []any) any {
	return NewNewStmt(rt.As[*LocalVar](args[0]), rt.CastSeq[*Field](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// AbstractAssign is an assignment to a field or a local variable.
type AbstractAssign interface {
	Stmt
	Is_AbstractAssign()
	Lhs() Lhs
	Rhs() Exp
}

// AbstractAssignObjT is the companion object of AbstractAssign.
type AbstractAssignObjT struct{ _ byte }

var AbstractAssignObj = &AbstractAssignObjT{}

// Apply builds a LocalVarAssign or a FieldAssign, depending on the kind of lhs.
func (*AbstractAssignObjT) Apply(lhs Lhs, rhs Exp, pos Position, info Info, errT ErrorTrafo) AbstractAssign {
	switch l := lhs.(type) {
	case *LocalVar:
		return NewLocalVarAssign(l, rhs, pos, info, errT)
	case *FieldAccess:
		return NewFieldAssign(l, rhs, pos, info, errT)
	}
	panic(rt.NewMatchError(lhs))
}

// Unapply extracts lhs and rhs of an AbstractAssign.
func (*AbstractAssignObjT) Unapply(a AbstractAssign) rt.Option[rt.Tuple2[Lhs, Exp]] {
	return rt.Some(rt.T2(a.Lhs(), a.Rhs()))
}

// LocalVarAssign is an assignment to a local variable.
type LocalVarAssign struct {
	StmtBase
	lhs   *LocalVar
	rhs   Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewLocalVarAssign(lhs *LocalVar, rhs Exp, pos Position, info Info, errT ErrorTrafo) *LocalVarAssign {
	x := &LocalVarAssign{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, lhs: lhs, rhs: rhs}
	x.InitSelf(x)
	return x
}
func (x *LocalVarAssign) Is_AbstractAssign() {}
func (x *LocalVarAssign) Lhs() Lhs           { return x.lhs }
func (x *LocalVarAssign) Rhs() Exp           { return x.rhs }
func (x *LocalVarAssign) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			rt.Concat(
				statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
				Consistency.CheckPure(x.rhs),
			),
			statement_errIfMsg(!Consistency.IsAssignable(x.rhs, x.lhs), func() string { return fmt.Sprintf("Right-hand side %s is not assignable to left-hand side %s.", rt.Str(x.rhs), rt.Str(x.lhs)) }, x.lhs.Pos()),
		)
	})
}
func (*LocalVarAssign) ProductPrefix() string    { return "LocalVarAssign" }
func (x *LocalVarAssign) ProductElements() []any { return []any{x.lhs, x.rhs} }
func (*LocalVarAssign) ConstructFrom(args []any) any {
	return NewLocalVarAssign(rt.As[*LocalVar](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// FieldAssign is an assignment to a field variable.
type FieldAssign struct {
	StmtBase
	lhs   *FieldAccess
	rhs   Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewFieldAssign(lhs *FieldAccess, rhs Exp, pos Position, info Info, errT ErrorTrafo) *FieldAssign {
	x := &FieldAssign{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, lhs: lhs, rhs: rhs}
	x.InitSelf(x)
	return x
}
func (x *FieldAssign) Is_AbstractAssign() {}
func (x *FieldAssign) Lhs() Lhs           { return x.lhs }
func (x *FieldAssign) Rhs() Exp           { return x.rhs }
func (x *FieldAssign) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			rt.Concat(
				statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
				Consistency.CheckPure(x.rhs),
			),
			statement_errIfMsg(!Consistency.IsAssignable(x.rhs, x.lhs), func() string { return fmt.Sprintf("Right-hand side %s is not assignable to left-hand side %s.", rt.Str(x.rhs), rt.Str(x.lhs)) }, x.lhs.Pos()),
		)
	})
}
func (*FieldAssign) ProductPrefix() string    { return "FieldAssign" }
func (x *FieldAssign) ProductElements() []any { return []any{x.lhs, x.rhs} }
func (*FieldAssign) ConstructFrom(args []any) any {
	return NewFieldAssign(rt.As[*FieldAccess](args[0]), rt.As[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// MethodCall is a method call.
type MethodCall struct {
 sourceMethodCallList *sourceMethodCallListOwner
	StmtBase
	methodName string
	args       []Exp
	targets    []*LocalVar
    sourceMethodCallVectors *scopedSourceMethodCallVectors
	check      rt.Lazy[[]*ConsistencyError]
}

func NewMethodCall(methodName string, args []Exp, targets []*LocalVar, pos Position, info Info, errT ErrorTrafo) *MethodCall {
	x := &MethodCall{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, methodName: methodName, args: args, targets: targets}
	x.InitSelf(x)
	return x
}
func (x *MethodCall) MethodName() string   { return x.methodName }
func (x *MethodCall) Args() []Exp          { return x.args }
func (x *MethodCall) Targets() []*LocalVar { return x.targets }
func (x *MethodCall) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		var s []*ConsistencyError
		if !Consistency.NoResult(x) {
			s = append(s, NewConsistencyError("Result variables are only allowed in postconditions of functions.", x.pos))
		}
		if !Consistency.NoDuplicates(x.targets) {
			s = append(s, NewConsistencyError("Targets are not allowed to have duplicates", x.pos))
		}
		s = rt.Concat(s, rt.FlatMap(x.args, func(e Exp) []*ConsistencyError { return Consistency.CheckPure(e) }))
		return s
	})
}
func (*MethodCall) ProductPrefix() string    { return "MethodCall" }
func (x *MethodCall) ProductElements() []any { return []any{x.methodName, x.args, x.targets} }
func (*MethodCall) ConstructFrom(args []any) any {
	return NewMethodCall(rt.As[string](args[0]), rt.CastSeq[Exp](args[1]), rt.CastSeq[*LocalVar](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// MethodCallObjT is the companion object of MethodCall.
type MethodCallObjT struct{ _ byte }

var MethodCallObj = &MethodCallObjT{}

// Apply builds a MethodCall from a Method: MethodCall(method.name, args, targets)(pos, info, errT).
func (*MethodCallObjT) Apply(method *Method, args []Exp, targets []*LocalVar, pos Position, info Info, errT ErrorTrafo) *MethodCall {
	return NewMethodCall(method.Name(), args, targets, pos, info, errT)
}

// Exhale is an exhale statement.
type Exhale struct {
	StmtBase
	exp   Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewExhale(exp Exp, pos Position, info Info, errT ErrorTrafo) *Exhale {
	x := &Exhale{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, exp: exp}
	x.InitSelf(x)
	return x
}
func (x *Exhale) Exp() Exp { return x.exp }
func (x *Exhale) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
			statement_errIfMsg(!x.exp.IsSubtype(Bool), func() string { return fmt.Sprintf("Assertion to exhale must be of type Bool, but found %s", rt.Str(x.exp.Typ())) }, x.exp.Pos()),
		)
	})
}
func (*Exhale) ProductPrefix() string    { return "Exhale" }
func (x *Exhale) ProductElements() []any { return []any{x.exp} }
func (*Exhale) ConstructFrom(args []any) any {
	return NewExhale(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// Inhale is an inhale statement.
type Inhale struct {
	StmtBase
	exp   Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewInhale(exp Exp, pos Position, info Info, errT ErrorTrafo) *Inhale {
	x := &Inhale{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, exp: exp}
	x.InitSelf(x)
	return x
}
func (x *Inhale) Exp() Exp { return x.exp }
func (x *Inhale) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
			statement_errIfMsg(!x.exp.IsSubtype(Bool), func() string { return fmt.Sprintf("Assertion to inhale must be of type Bool, but found %s", rt.Str(x.exp.Typ())) }, x.exp.Pos()),
		)
	})
}
func (*Inhale) ProductPrefix() string    { return "Inhale" }
func (x *Inhale) ProductElements() []any { return []any{x.exp} }
func (*Inhale) ConstructFrom(args []any) any {
	return NewInhale(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// Assert is an assert statement.
type Assert struct {
	StmtBase
	exp   Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewAssert(exp Exp, pos Position, info Info, errT ErrorTrafo) *Assert {
	x := &Assert{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, exp: exp}
	x.InitSelf(x)
	return x
}
func (x *Assert) Exp() Exp { return x.exp }
func (x *Assert) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
			statement_errIfMsg(!x.exp.IsSubtype(Bool), func() string { return fmt.Sprintf("Assertion to assert must be of type Bool, but found %s", rt.Str(x.exp.Typ())) }, x.exp.Pos()),
		)
	})
}
func (*Assert) ProductPrefix() string    { return "Assert" }
func (x *Assert) ProductElements() []any { return []any{x.exp} }
func (*Assert) ConstructFrom(args []any) any {
	return NewAssert(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// Assume is an assume statement.
type Assume struct {
	StmtBase
	exp   Exp
	check rt.Lazy[[]*ConsistencyError]
}

func NewAssume(exp Exp, pos Position, info Info, errT ErrorTrafo) *Assume {
	x := &Assume{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, exp: exp}
	x.InitSelf(x)
	return x
}
func (x *Assume) Exp() Exp { return x.exp }
func (x *Assume) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return statement_errIfMsg(!x.exp.IsSubtype(Bool), func() string { return fmt.Sprintf("Assertion to assume must be of type Bool, but found %s", rt.Str(x.exp.Typ())) }, x.exp.Pos())
	})
}
func (*Assume) ProductPrefix() string    { return "Assume" }
func (x *Assume) ProductElements() []any { return []any{x.exp} }
func (*Assume) ConstructFrom(args []any) any {
	return NewAssume(rt.As[Exp](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// Fold is a fold statement.
type Fold struct {
	StmtBase
	acc   *PredicateAccessPredicate
	check rt.Lazy[[]*ConsistencyError]
}

func NewFold(acc *PredicateAccessPredicate, pos Position, info Info, errT ErrorTrafo) *Fold {
	x := &Fold{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, acc: acc}
	x.InitSelf(x)
	return x
}
func (x *Fold) Acc() *PredicateAccessPredicate { return x.acc }
func (x *Fold) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos)
	})
}
func (*Fold) ProductPrefix() string    { return "Fold" }
func (x *Fold) ProductElements() []any { return []any{x.acc} }
func (*Fold) ConstructFrom(args []any) any {
	return NewFold(rt.As[*PredicateAccessPredicate](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// Unfold is an unfold statement.
type Unfold struct {
	StmtBase
	acc   *PredicateAccessPredicate
	check rt.Lazy[[]*ConsistencyError]
}

func NewUnfold(acc *PredicateAccessPredicate, pos Position, info Info, errT ErrorTrafo) *Unfold {
	x := &Unfold{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, acc: acc}
	x.InitSelf(x)
	return x
}
func (x *Unfold) Acc() *PredicateAccessPredicate { return x.acc }
func (x *Unfold) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos)
	})
}
func (*Unfold) ProductPrefix() string    { return "Unfold" }
func (x *Unfold) ProductElements() []any { return []any{x.acc} }
func (*Unfold) ConstructFrom(args []any) any {
	return NewUnfold(rt.As[*PredicateAccessPredicate](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// Package packages a magic wand.
type Package struct {
	StmtBase
	wand        *MagicWand
	proofScript *Seqn
	check       rt.Lazy[[]*ConsistencyError]
}

func NewPackage(wand *MagicWand, proofScript *Seqn, pos Position, info Info, errT ErrorTrafo) *Package {
	x := &Package{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, wand: wand, proofScript: proofScript}
	x.InitSelf(x)
	return x
}
func (x *Package) Wand() *MagicWand   { return x.wand }
func (x *Package) ProofScript() *Seqn { return x.proofScript }
func (x *Package) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
			statement_errIfMsg(!x.wand.IsSubtype(Wand), func() string { return fmt.Sprintf("Expected wand but found %s (%s)", rt.Str(x.wand.Typ()), rt.Str(x.wand)) }, x.wand.Pos()),
		)
	})
}
func (*Package) ProductPrefix() string    { return "Package" }
func (x *Package) ProductElements() []any { return []any{x.wand, x.proofScript} }
func (*Package) ConstructFrom(args []any) any {
	return NewPackage(rt.As[*MagicWand](args[0]), rt.As[*Seqn](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Apply applies a magic wand.
type Apply struct {
	StmtBase
	exp   *MagicWand
	check rt.Lazy[[]*ConsistencyError]
}

func NewApply(exp *MagicWand, pos Position, info Info, errT ErrorTrafo) *Apply {
	x := &Apply{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, exp: exp}
	x.InitSelf(x)
	return x
}
func (x *Apply) Exp() *MagicWand { return x.exp }
func (x *Apply) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
			statement_errIfMsg(!x.exp.IsSubtype(Wand), func() string { return fmt.Sprintf("Expected wand but found %s (%s)", rt.Str(x.exp.Typ()), rt.Str(x.exp)) }, x.exp.Pos()),
		)
	})
}
func (*Apply) ProductPrefix() string    { return "Apply" }
func (x *Apply) ProductElements() []any { return []any{x.exp} }
func (*Apply) ConstructFrom(args []any) any {
	return NewApply(rt.As[*MagicWand](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// Seqn is a sequence of statements.
type Seqn struct {
	StmtBase
	ScopeMixin
	ss                     []Stmt
	sourceOutlineVectors *scopedSourceOutlineSeqnVectors
    sourceMethodBackAssignments *scopedSourceMethodBackAssignments
    sourceDefaultMethodSeqn *scopedSourceDefaultMethodSeqn
    sourceOutlineGeneratedLower *scopedSourceOutlineGeneratedLower
    sourceParsedSeqn *sourceParsedSeqnOwner
    sourceTerminationSeqn *sourceTerminationSeqnOwner
    sourceGeneratedSeqnScope SourceDomainSeq[Declaration]
    sourceOutlineLegacyScope *scopedSourceOutlineSeqnVectors
	scopedSeqnDeclarations []Declaration
	scopedDecls            rt.Lazy[[]Declaration]
}

func NewSeqn(ss []Stmt, scopedSeqnDeclarations []Declaration, pos Position, info Info, errT ErrorTrafo) *Seqn {
	x := &Seqn{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, ss: ss, scopedSeqnDeclarations: scopedSeqnDeclarations}
	x.InitSelf(x)
	return x
}
func (x *Seqn) Ss() []Stmt                            { return x.ss }
func (x *Seqn) ScopedSeqnDeclarations() []Declaration { return x.scopedSeqnDeclarations }

// ScopedDecls: scoped declarations of extended statements (contributed by plugins) as well as the
// declarations of the sequence itself.
func (x *Seqn) ScopedDecls() []Declaration {
    if x.sourceTerminationSeqn!=nil{v,k:=sourceTerminationMixedSeqnScope(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual termination Seqn scope"})};return v.values()}
    if sourceParsedSeqnMarked(x){return sourceParsedSeqnScope(x)}
    if x.sourceOutlineVectors!=nil{_,v,k:=sourceOutlineLegacyScopedDecls(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual older Outline Seqn scope"})};return v}
    if sourceGeneratedSeqnScopeMarked(x){
       v,k:=sourceGeneratedSeqnScopedDecls(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual generated Seqn scope"})};return v.values()
    }
	return x.scopedDecls.Get(func() []Declaration {
		return rt.Concat(x.scopedSeqnDeclarations, rt.FlatMap(x.ss, func(s Stmt) []Declaration {
			if es, ok := s.(ExtensionStmt); ok {
				return es.DeclarationsInParentScope()
			}
			return nil
		}))
	})
}
func (x *Seqn) TransitiveScopedDecls() []Declaration {
    if x.sourceTerminationSeqn!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Seqn native transitive scope held"})}
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}
func (*Seqn) ProductPrefix() string    { return "Seqn" }
func (x *Seqn) ProductElements() []any { if x.sourceTerminationSeqn!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Seqn native product held"})};return []any{x.ss, x.scopedSeqnDeclarations} }
func (x *Seqn) ConstructFrom(args []any) any {
    if x.sourceTerminationSeqn!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Seqn native constructor held"})}
	return NewSeqn(rt.CastSeq[Stmt](args[0]), rt.CastSeq[Declaration](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// If is an if control statement.
type If struct {
	StmtBase
    sourceOutlineIf *scopedSourceOutlineIfOwner
	cond  Exp
	thn   *Seqn
	els   *Seqn
	check rt.Lazy[[]*ConsistencyError]
}

func NewIf(cond Exp, thn *Seqn, els *Seqn, pos Position, info Info, errT ErrorTrafo) *If {
	x := &If{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, cond: cond, thn: thn, els: els}
	x.InitSelf(x)
	return x
}
func (x *If) Cond() Exp  { return x.cond }
func (x *If) Thn() *Seqn { return x.thn }
func (x *If) Els() *Seqn { return x.els }
func (x *If) Check() []*ConsistencyError {
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			Consistency.CheckPure(x.cond),
			statement_errIfMsg(!x.cond.IsSubtype(Bool), func() string { return fmt.Sprintf("If condition must be of type Bool, but found %s", rt.Str(x.cond.Typ())) }, x.cond.Pos()),
			statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
		)
	})
}
func (*If) ProductPrefix() string    { return "If" }
func (x *If) ProductElements() []any { return []any{x.cond, x.thn, x.els} }
func (*If) ConstructFrom(args []any) any {
	return NewIf(rt.As[Exp](args[0]), rt.As[*Seqn](args[1]), rt.As[*Seqn](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// While is a while loop.
type While struct {
	StmtBase
    sourceOutlineWhile *scopedSourceOutlineWhileOwner
    sourceParsedWhile *sourceParsedWhileOwner
	cond  Exp
	invs  []Exp
	body  *Seqn
	check rt.Lazy[[]*ConsistencyError]
}

func NewWhile(cond Exp, invs []Exp, body *Seqn, pos Position, info Info, errT ErrorTrafo) *While {
	x := &While{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, cond: cond, invs: invs, body: body}
	x.InitSelf(x)
	return x
}
func (x *While) Cond() Exp   { return x.cond }
func (x *While) Invs() []Exp { return x.invs }
func (x *While) Body() *Seqn { return x.body }
func (x *While) Check() []*ConsistencyError {
    if x.sourceOutlineWhile!=nil{v,k:=sourceControlWhileCheck(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ControlWhile check"})};return v.Values()}
    if sourceParsedWhileMarked(x){return sourceParsedWhileCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
			Consistency.CheckPure(x.cond),
			rt.FlatMap(x.invs, func(e Exp) []*ConsistencyError { return Consistency.CheckNonPostContract(e) }),
			statement_errIfMsg(!x.cond.IsSubtype(Bool), func() string { return fmt.Sprintf("While loop condition must be of type Bool, but found %s", rt.Str(x.cond.Typ())) }, x.cond.Pos()),
			rt.FlatMap(x.invs, func(e Exp) []*ConsistencyError { return Consistency.CheckNoPermForpermExceptInhaleExhale(e) }),
		)
	})
}
func (*While) ProductPrefix() string    { return "While" }
func (x *While) ProductElements() []any { return []any{x.cond, x.invs, x.body} }
func (*While) ConstructFrom(args []any) any {
	return NewWhile(rt.As[Exp](args[0]), rt.CastSeq[Exp](args[1]), rt.As[*Seqn](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// Label is a named label. Labels can be used by gotos as jump targets, and by labelled old-expressions
// to refer to the state as it existed at that label.
type Label struct {
	StmtBase
	name  string
	invs  []Exp
	check rt.Lazy[[]*ConsistencyError]
	sourceControlLabel *Label // canonical Nil invariant source occurrence, never ordinary Label
    sourceMethodReturnLabel *Label
    sourceMethodReturnInvs *scopedSourceOutlineVectorId // actual selected Vector.empty, not Nil
    sourceParsedLabel *sourceParsedLabelOwner
}

func NewLabel(name string, invs []Exp, pos Position, info Info, errT ErrorTrafo) *Label {
	x := &Label{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, name: name, invs: invs}
	x.InitSelf(x)
	return x
}
func (*Label) Is_Declaration() {}
func (x *Label) Name() string  { return x.name }
func (x *Label) Invs() []Exp   { return x.invs }
func (x *Label) Check() []*ConsistencyError {
    if sourceGeneratedLabelMarked(x){v,k:=sourceGeneratedLabelCheck(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual generated Label check"})};return v.Values()}
    if sourceParsedLabelMarked(x){return sourceParsedLabelCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
			rt.FlatMap(x.invs, func(i Exp) []*ConsistencyError {
				return statement_errIfMsg(!i.IsSubtype(Bool), func() string { return fmt.Sprintf("Label invariants must be of type Bool, but found %s", rt.Str(i.Typ())) }, i.Pos())
			}),
		)
	})
}
func (*Label) ProductPrefix() string    { return "Label" }
func (x *Label) ProductElements() []any { return []any{x.name, x.invs} }
func (*Label) ConstructFrom(args []any) any {
	return NewLabel(rt.As[string](args[0]), rt.CastSeq[Exp](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Goto is a goto statement.  Note that goto's in Viper are limited to forward jumps, and a jump cannot enter
// a loop but might leave one or several loops.  This ensures that the only back edges in the
// control flow graph are due to while loops.
type Goto struct {
	StmtBase
	target string
}

func NewGoto(target string, pos Position, info Info, errT ErrorTrafo) *Goto {
	x := &Goto{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, target: target}
	x.InitSelf(x)
	return x
}
func (x *Goto) Target() string         { return x.target }
func (*Goto) ProductPrefix() string    { return "Goto" }
func (x *Goto) ProductElements() []any { return []any{x.target} }
func (*Goto) ConstructFrom(args []any) any {
	return NewGoto(rt.As[string](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// LocalVarDeclStmt is a local variable declaration statement.
//
// [2016-12-22 Malte] Introduced so that local variables can be declared inside loops in the
// CFG-representation. This decision should be reevaluated when we consider introducing proper
// scopes.
type LocalVarDeclStmt struct {
	StmtBase
 sourceCfgDecl *sourceCfgDeclStmtOwner
	decl *LocalVarDecl
}

func NewLocalVarDeclStmt(decl *LocalVarDecl, pos Position, info Info, errT ErrorTrafo) *LocalVarDeclStmt {
	x := &LocalVarDeclStmt{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, decl: decl}
	x.InitSelf(x)
	return x
}
func (x *LocalVarDeclStmt) Decl() *LocalVarDecl { if x.sourceCfgDecl!=nil&&!sourceCfgDeclStmtKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"source Cfg LocalVarDeclStmt owner"})};return x.decl }
func (*LocalVarDeclStmt) ProductPrefix() string { return "LocalVarDeclStmt" }
func (x *LocalVarDeclStmt) ProductElements() []any {
 if x.sourceCfgDecl!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source Cfg LocalVarDeclStmt raw product held"})}
	return []any{x.decl}
}
func (*LocalVarDeclStmt) ConstructFrom(args []any) any {
	return NewLocalVarDeclStmt(rt.As[*LocalVarDecl](args[0]), rt.As[Position](args[1]), rt.As[Info](args[2]), rt.As[ErrorTrafo](args[3]))
}

// Quasihavoc statement.
// Replaces the quasihavocked resource's snapshot with a fresh snapshot.
// The optional lhs provides a guard, under which the resource is quasihavocked. For example,
//
//	quasihavoc c ==> Pred(x)
//
// means that we only quasihavoc Pred(x) if the condition c is true.
// The quasihavocall variant of this statement allows one to quasihavoc an unbounded number of resources
type Quasihavoc struct {
    sourceHavoc *sourceParsedHavocOwner
	StmtBase
	lhs   rt.Option[Exp]
	exp   ResourceAccess
	check rt.Lazy[[]*ConsistencyError]
}

func NewQuasihavoc(lhs rt.Option[Exp], exp ResourceAccess, pos Position, info Info, errT ErrorTrafo) *Quasihavoc {
	x := &Quasihavoc{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, lhs: lhs, exp: exp}
	x.InitSelf(x)
	return x
}
func (x *Quasihavoc) Lhs() rt.Option[Exp] { return x.lhs }
func (x *Quasihavoc) Exp() ResourceAccess { return x.exp }
func (x *Quasihavoc) Check() []*ConsistencyError {
    if sourceParsedHavocMarked(x){return sourceParsedHavocCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		// Sanity checks of properties that should be guaranteed by earlier phases of the front end. These checks
		// are similar to the ones provided by inhale and exhale statements.
		return rt.Concat(
			statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
			statement_errIfMsg(x.lhs.NonEmpty() && !x.lhs.Get().IsSubtype(Bool), func() string { return fmt.Sprintf("Left side of quasihavoc implication must be of type Bool, but found %s", rt.Str(x.exp.Typ())) }, x.exp.Pos()),
		)
	})
}
func (*Quasihavoc) ProductPrefix() string    { return "Quasihavoc" }
func (x *Quasihavoc) ProductElements() []any { return []any{x.lhs, x.exp} }
func (*Quasihavoc) ConstructFrom(args []any) any {
	return NewQuasihavoc(rt.CastOption[Exp](args[0]), rt.As[ResourceAccess](args[1]), rt.As[Position](args[2]), rt.As[Info](args[3]), rt.As[ErrorTrafo](args[4]))
}

// Quasihavocall statement (see quasiavoc statement)
// Must extend Scope because it declares quantified variables.
type Quasihavocall struct {
    sourceHavoc *sourceParsedHavocOwner
	StmtBase
	ScopeMixin
	vars        []*LocalVarDecl
	lhs         rt.Option[Exp]
	exp         ResourceAccess
	scopedDecls []Declaration
	check       rt.Lazy[[]*ConsistencyError]
}

func NewQuasihavocall(vars []*LocalVarDecl, lhs rt.Option[Exp], exp ResourceAccess, pos Position, info Info, errT ErrorTrafo) *Quasihavocall {
	x := &Quasihavocall{StmtBase: StmtBase{pos: pos, info: info, errT: errT}, vars: vars, lhs: lhs, exp: exp}
	x.InitSelf(x)
	x.scopedDecls = rt.Up[Declaration](vars)
	return x
}
func (x *Quasihavocall) Vars() []*LocalVarDecl      { return x.vars }
func (x *Quasihavocall) Lhs() rt.Option[Exp]        { return x.lhs }
func (x *Quasihavocall) Exp() ResourceAccess        { return x.exp }
func (x *Quasihavocall) ScopedDecls() []Declaration { if sourceParsedHavocMarked(x){if _,known:=sourceParsedHavocFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Havocall scope"})}};return x.scopedDecls }
func (x *Quasihavocall) TransitiveScopedDecls() []Declaration {
	return Scope_TransitiveScopedDecls(x, &x.ScopeMixin)
}
func (x *Quasihavocall) Check() []*ConsistencyError {
    if sourceParsedHavocMarked(x){return sourceParsedHavocCheck(x)}
	return x.check.Get(func() []*ConsistencyError {
		return rt.Concat(
			statement_errIf(!Consistency.NoResult(x), "Result variables are only allowed in postconditions of functions.", x.pos),
			statement_errIfMsg(x.lhs.NonEmpty() && !x.lhs.Get().IsSubtype(Bool), func() string { return fmt.Sprintf("Left side of quasihavocall implication must be of type Bool, but found %s", rt.Str(x.exp.Typ())) }, x.exp.Pos()),
		)
	})
}
func (*Quasihavocall) ProductPrefix() string    { return "Quasihavocall" }
func (x *Quasihavocall) ProductElements() []any { return []any{x.vars, x.lhs, x.exp} }
func (*Quasihavocall) ConstructFrom(args []any) any {
	return NewQuasihavocall(rt.CastSeq[*LocalVarDecl](args[0]), rt.CastOption[Exp](args[1]), rt.As[ResourceAccess](args[2]), rt.As[Position](args[3]), rt.As[Info](args[4]), rt.As[ErrorTrafo](args[5]))
}

// ExtensionStmt is a generic statement type to extend the AST. New statement-typed AST nodes can
// be defined by creating new case classes extending this trait. AST nodes of these types should
// always be converted to standard Silver nodes, and therefore never reach the backend verifiers.
type ExtensionStmt interface {
	Stmt
	Is_ExtensionStmt()
	ExtensionSubnodes() []Node
	PrettyPrint() Cont
	// DeclarationsInParentScope: declarations contributed by this statement that should be added
	// to the parent scope. def declarationsInParentScope: Seq[Declaration] = Seq.empty
	DeclarationsInParentScope() []Declaration
}
