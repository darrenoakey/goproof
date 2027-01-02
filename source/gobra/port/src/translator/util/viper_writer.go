// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/util/ViperWriter.scala (Gobra commit baa53cceb32035d0edf36bad9f132a92a16d8d06).
//
// Translation notes:
//   - Scala sealed traits/case classes become Go interfaces with exported marker methods (so
//     other packages may implement the extension traits, as Scala subclasses can).
//   - Scala LeveledViperWriter[K,S] becomes generic functions over a DataKindCompanion, because
//     Go methods cannot take their own type parameters.
//   - Scala's `for` comprehensions over writers are written as explicit Combine/Map calls, in the
//     same left-to-right sum order that flatMap produces.
//   - Default-only ctx parameters that the Scala code never uses (CodeSum.asExpr, pure) are dropped.
//   - Writer guards check the result without changing the accumulated writer state.
// The reporting source extractor reads the original Gobra metadata from Silver errors.
package util

import (
	"fmt"

	internal "gobra-direct/ast/ast_internal"
	"gobra-direct/reporting"
	"gobra-direct/translator/library/conditions"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	ast "gobra-direct/viper/silver"
)

type ErrorTransformer = reporting.ErrorTransformer
type ReasonTransformer = reporting.ReasonTransformer
type VerifierInfo = *reporting.SourceVerifierInfo
type ErrorReason = ast.ErrorReason

// ReasonFn is Scala (Source.Verifier.Info, ErrorReason) => VerificationError.
type ReasonFn = func(VerifierInfo, ErrorReason) reporting.VerificationError

// Unit is Scala Unit.
type Unit = struct{}

// Pair is Scala Tuple2.
type Pair[A, B any] struct {
	First  A
	Second B
}

// ---- data kinds (sealed trait hierarchy) -------------------------------------------------------

// DataKind is Scala sealed trait DataKind.
type DataKind interface{ IsDataKind() }

// Collectible is Scala trait Collectible extends DataKind.
type Collectible interface {
	DataKind
	IsCollectible()
}

// MemberKind is Scala trait MemberKind extends DataKind.
type MemberKind interface {
	DataKind
	IsMemberKind()
}

// MemberCollectible is Scala trait MemberCollectible extends MemberKind with Collectible.
type MemberCollectible interface {
	MemberKind
	Collectible
	IsMemberCollectible()
}

// CodeKind is Scala trait CodeKind extends DataKind.
type CodeKind interface {
	DataKind
	IsCodeKind()
}

// CodeCollectible is Scala trait CodeCollectible extends CodeKind with Collectible.
type CodeCollectible interface {
	CodeKind
	Collectible
	IsCodeCollectible()
}

// Code is Scala sealed trait Code extends CodeKind (kept in order to preserve stmt-like output).
type Code interface {
	CodeKind
	IsPure() bool
}

// DataSum is Scala sealed trait DataSum.
type DataSum interface{ IsDataSum() }

// DataContainer is Scala case class DataContainer[T <: DataKind](data, remainder).
// Its source vectors are immutable. The native value handle retains
// constructor-owned read-only projections and one actual source lazy
// val cell; Writer.map/cut copies the handle, not the lazy state.
// Constructors creating a new container always allocate a fresh cell.
// No generic Vector occurrence or case-class equality/hash claim.
type DataContainer[T DataKind] struct{
    data []T
    remainder []DataKind
    all *rt.Lazy[[]DataKind]
}
func newDataContainer[T DataKind](data []T,remainder []DataKind)DataContainer[T]{
    return DataContainer[T]{data:append([]T(nil),data...),remainder:append([]DataKind(nil),remainder...),all:new(rt.Lazy[[]DataKind])}
}
// Data and Remainder project the two source immutable vals. Native
// callers receive independent slice storage, not permission to
// mutate the source constructor's retained vectors.
func (c DataContainer[T]) Data()[]T{return append([]T(nil),c.data...)}
func (c DataContainer[T]) Remainder()[]DataKind{return append([]DataKind(nil),c.remainder...)}

// Combine is DataContainer.combine(other).
func (c DataContainer[T]) Combine(other DataContainer[T])DataContainer[T]{
    return newDataContainer(appendAll(c.data,other.data),appendAll(c.remainder,other.remainder))
}

// All is actual source lazy val all: data ++ remainder. The one
// source-owned cell publishes on successful initialization once;
// return a separate native read-only projection. Unmatched PF zero
// Writer placeholders do not denote constructed DataContainers.
func (c DataContainer[T]) All()[]DataKind{
    if c.all==nil{panic("source Writer DataContainer has no constructor-owned lazy state")}
    all:=c.all.Get(func()[]DataKind{
        out:=make([]DataKind,0,len(c.data)+len(c.remainder))
        for _,d:=range c.data{out=append(out,d)}
        return append(out,c.remainder...)
    })
    return append([]DataKind{},all...)
}

// Split is DataContainer.split: (DataContainer(data, empty), remainder).
func (c DataContainer[T]) Split()(DataContainer[T],[]DataKind){
    return newDataContainer(c.data,nil),c.Remainder()
}

// EmptyContainer is DataContainer.empty, a fresh case class instance.
func EmptyContainer[T DataKind]()DataContainer[T]{return newDataContainer[T](nil,nil)}

// Actual DataContainer.combine(sums): unzip source pairs, flatten datas,
// then remainders; fresh constructor state for the resulting product.
func CombineContainers[T DataKind](sums []DataContainer[T])DataContainer[T]{
    datas:=make([][]T,len(sums))
    remainders:=make([][]DataKind,len(sums))
    for i,s:=range sums{datas[i],remainders[i]=s.data,s.remainder}
    var data []T
    for _,ds:=range datas{data=append(data,ds...)}
    var remainder []DataKind
    for _,rs:=range remainders{remainder=append(remainder,rs...)}
    return newDataContainer(data,remainder)
}

// CollectData is DataContainer.collect(f): f applied to data then remainder, Scala collect semantics.
func CollectData[T DataKind, X any](c DataContainer[T], f func(DataKind) (X, bool)) []X {
	var out []X
	for _, d := range c.data {
		if x, ok := f(d); ok {
			out = append(out, x)
		}
	}
	for _, d := range c.remainder {
		if x, ok := f(d); ok {
			out = append(out, x)
		}
	}
	return out
}

// DropData is DataContainer.drop(f): removes elements f matches (returning them), keeps the rest.
func DropData[T DataKind, X any](c DataContainer[T], f func(DataKind) (X, bool)) (DataContainer[T], []X) {
	var newData []T
	var collected []X
	for _, d := range c.data {
		if x, ok := f(d); ok {
			collected = append(collected, x)
		} else {
			newData = append(newData, d)
		}
	}
	var newRemainder []DataKind
	for _, d := range c.remainder {
		if x, ok := f(d); ok {
			collected = append(collected, x)
		} else {
			newRemainder = append(newRemainder, d)
		}
	}
	return newDataContainer(newData,newRemainder), collected
}

// DataKindCompanion is Scala trait DataKindCompanion[K, S].
type DataKindCompanion[K DataKind, S DataSum] interface {
	Sum(data []K) S
	Unsum(s S) []K
	OwnKind(point DataKind) (K, bool)
}

// ContainerOf is DataKindCompanion.container(data): kinds owned by the companion go to Data, others to Remainder.
func ContainerOf[K DataKind, S DataSum](comp DataKindCompanion[K, S], data []DataKind) DataContainer[K] {
	var own []K
	var other []DataKind
	for _, e := range data {
		if k, ok := comp.OwnKind(e); ok {
			own = append(own, k)
		} else {
			other = append(other, e)
		}
	}
	return newDataContainer(own,other)
}

// ContainerOfSum is DataKindCompanion.container(sum: S).
func ContainerOfSum[K DataKind, S DataSum](comp DataKindCompanion[K, S], s S) DataContainer[K] {
	return ContainerOf(comp, asDataKinds(comp.Unsum(s)))
}

// ---- MemberLevel data ----------------------------------------------------------------------------

// ErrorT is Scala case class ErrorT(x: ErrorTransformer) extends MemberKind.
type ErrorT struct{ X ErrorTransformer }

func (ErrorT) IsDataKind()   {}
func (ErrorT) IsMemberKind() {}

// ReasonT is Scala case class ReasonT(x: ReasonTransformer) extends MemberKind.
type ReasonT struct{ X ReasonTransformer }

func (ReasonT) IsDataKind()   {}
func (ReasonT) IsMemberKind() {}

// MemberSum is Scala case class MemberSum(errorT, reasonT, collectibles).
type MemberSum struct {
	ErrorTs      []ErrorTransformer
	ReasonTs     []ReasonTransformer
	Collectibles []MemberCollectible
}

func (MemberSum) IsDataSum() {}

// MemberKindCompanion is Scala case object MemberKindCompanion.
type MemberKindCompanion struct{}

func (MemberKindCompanion) OwnKind(point DataKind) (MemberKind, bool) {
	k, ok := point.(MemberKind)
	return k, ok
}

func (MemberKindCompanion) Sum(data []MemberKind) MemberSum {
	var s MemberSum
	for _, d := range data {
		switch x := d.(type) {
		case ErrorT:
			s.ErrorTs = append(s.ErrorTs, x.X)
		case ReasonT:
			s.ReasonTs = append(s.ReasonTs, x.X)
		case MemberCollectible:
			s.Collectibles = append(s.Collectibles, x)
		default:
			panic(rt.NewMatchError(d))
		}
	}
	return s
}

func (MemberKindCompanion) Unsum(s MemberSum) []MemberKind {
	out := make([]MemberKind, 0, len(s.ErrorTs)+len(s.ReasonTs))
	for _, e := range s.ErrorTs {
		out = append(out, ErrorT{X: e})
	}
	for _, r := range s.ReasonTs {
		out = append(out, ReasonT{X: r})
	}
	return out
}

// ---- CodeLevel data ------------------------------------------------------------------------------

// Global is Scala case class Global(x: vpr.Declaration) extends CodeKind.
type Global struct{ X ast.Declaration }

func (Global) IsDataKind() {}
func (Global) IsCodeKind() {}

// Local is Scala case class Local(x: vpr.Declaration) extends CodeKind.
type Local struct{ X ast.Declaration }

func (Local) IsDataKind() {}
func (Local) IsCodeKind() {}

// Statement is Scala case class Statement(x: vpr.Stmt) extends Code.
type Statement struct{ X ast.Stmt }

func (Statement) IsDataKind() {}
func (Statement) IsCodeKind() {}
func (Statement) IsPure() bool { return false }

// Assumption is Scala case class Assumption(x: vpr.Exp) extends Code.
type Assumption struct{ X ast.Exp }

func (Assumption) IsDataKind() {}
func (Assumption) IsCodeKind() {}
func (Assumption) IsPure() bool { return false }

// Binding is Scala case class Binding(v: vpr.LocalVar, e: vpr.Exp) extends Code.
type Binding struct {
	V *ast.LocalVar
	E ast.Exp
}

func (Binding) IsDataKind() {}
func (Binding) IsCodeKind() {}
func (Binding) IsPure() bool { return true }

// CodeSum is Scala case class CodeSum(global, local, code, collectibles).
type CodeSum struct {
    // Actual selected Local accumulator witness, never inferred from Local slice.
    sourceOutlineLocal ast.ScopedSourceOutlineDeclVector
    sourceOutlineLocalKnown bool
    sourceOutlineCode *sourceOutlineCodeCell
    sourceOutlineCodeKnown bool
	Global       []ast.Declaration
	Local        []ast.Declaration
	Code         []Code
	Collectibles []CodeCollectible
}

func (CodeSum) IsDataSum() {}

// codeStmts maps Code to Viper statements (shared by asStatement and asExpr-free paths).
// Actual source nonempty Code Vector occurrence, created at each :+.
// Empty is the canonical Vector0 (nil cell only with known=true).
// Code case wrappers are value projections solely for actual map match,
// no source reference identity is inferred for the wrappers themselves.
type sourceOutlineCodeCell struct{values []Code}
func(s *CodeSum)appendSourceOutlineCode(code Code){
    if !s.sourceOutlineCodeKnown{return}
    switch code.(type){
    case Statement,Binding,Assumption:
    default:s.sourceOutlineCodeKnown=false;s.sourceOutlineCode=nil;return
    }
    var values []Code
    if s.sourceOutlineCode!=nil{values=s.sourceOutlineCode.values}
    if len(values)>=32{s.sourceOutlineCodeKnown=false;s.sourceOutlineCode=nil;return}
    out:=make([]Code,len(values)+1)
    copy(out,values)
    out[len(values)]=code
    s.sourceOutlineCode=&sourceOutlineCodeCell{out}
}
func (s CodeSum) codeStmts() []ast.Stmt {
    // Selected actual sum retains the source vector independently of
    // its native Code projection. Ordinary code map remains unchanged.
    codes:=s.Code
    if s.sourceOutlineCodeKnown{
        codes=nil
        if s.sourceOutlineCode!=nil{codes=s.sourceOutlineCode.values}
    }
	out := make([]ast.Stmt, 0, len(codes))
	for _, c := range codes {
		switch x := c.(type) {
		case Statement:
			out = append(out, x.X)
		case Binding:
			out = append(out, ast.NewLocalVarAssign(x.V, x.E, x.E.Pos(), x.E.Info(), x.E.ErrT()))
		case Assumption:
			out = append(out, ast.NewAssume(x.X, x.X.Pos(), x.X.Info(), x.X.ErrT()))
		}
	}
	return out
}

// AsStatementWithBody is CodeSum.asStatement(body): returns (stmt, globals, collectibles as DataKind).
func (s CodeSum) AsStatementWithBody(body ast.Stmt) (ast.Stmt, []ast.Declaration, []DataKind) {
	otherData := asDataKinds(s.Collectibles)
	codeStmts := s.codeStmts()
	var stmt ast.Stmt
	if len(codeStmts) == 0 && len(s.Local) == 0 {
		stmt = body
    }else if len(s.Code)>0&&s.sourceOutlineCodeKnown&&s.sourceOutlineCode!=nil&&len(codeStmts)==len(s.sourceOutlineCode.values)&&s.sourceOutlineLocalKnown&&s.sourceOutlineLocal.MatchesLocalDecls(s.Local)&&ast.ScopedSourceOutlineCodeBodyAdmitted(body){
        // Actual map callback results were constructed once above.
        // Bind their fresh Vector1 at this actual selected map result,
        // then append body and construct the original source local Seqn.
        mapped,known:=ast.ScopedSourceOutlineMappedCodeStmts(codeStmts)
        if known{
            seqn,known:=ast.ScopedSourceOutlineCodeSumCodeSeqn(mapped,body,s.sourceOutlineLocal)
            if known{return seqn,s.Global,otherData}
        }
        // Preserve the previous unbound native projection when this
        // selected vector or concrete statement shape is unavailable.
        stmt=ast.NewSeqn(append(codeStmts,body),s.Local,ast.NoPosition,ast.NoInfo,ast.NoTrafos)
    }else if len(s.Code)==0&&len(codeStmts)==0&&s.sourceOutlineLocalKnown&&s.sourceOutlineLocal.MatchesLocalDecls(s.Local)&&ast.ScopedSourceOutlineMemberBlockStmtAdmitted(body){
        // Actual empty code map :+ body creates fresh Vector1; local is the retained source Vector from sum.
        seqn,known:=ast.ScopedSourceOutlineCodeSumSeqn(body,s.sourceOutlineLocal)
        if !known{panic(internal.ScopedLookupTableUnavailable{Stage:"source CodeSum.asStatement retained local wrapper"})}
        stmt=seqn
	} else {
		stmt = ast.NewSeqn(append(codeStmts, body), s.Local, ast.NoPosition, ast.NoInfo, ast.NoTrafos)
	}
	return stmt, s.Global, otherData
}

// AsStatement is CodeSum.asStatement (no body): returns (stmt, globals, collectibles as DataKind).
func (s CodeSum) AsStatement() (ast.Stmt, []ast.Declaration, []DataKind) {
	otherData := asDataKinds(s.Collectibles)
	codeStmts := s.codeStmts()
    // Actual selected no-body source map result; only the immediate
    // source sum's retained Code/Local occurrences. Never certify a
    // skipped native Code projection or unrelated copied CodeSum.
    if s.sourceOutlineCodeKnown&&s.sourceOutlineLocalKnown&&len(s.Code)==len(codeStmts)&&
        s.sourceOutlineLocal.MatchesLocalDecls(s.Local)&&
        ((len(s.Code)==0&&s.sourceOutlineCode==nil)||(s.sourceOutlineCode!=nil&&len(s.sourceOutlineCode.values)==len(s.Code))){
        if stmt,known:=ast.ScopedSourceCodeSumUnitSeqn(codeStmts,s.sourceOutlineLocal);known{
            return stmt,s.Global,otherData
        }
    }
	stmt := ast.NewSeqn(codeStmts, s.Local, ast.NoPosition, ast.NoInfo, ast.NoTrafos)
	return stmt, s.Global, otherData
}

// AsExpr is CodeSum.asExpr(body): folds bindings into let-expressions, rejecting statements.
func (s CodeSum) AsExpr(body ast.Exp) (ast.Exp, []ast.Declaration, []ast.Declaration, []DataKind) {
	otherData := asDataKinds(s.Collectibles)
	w := body
	for i := len(s.Code) - 1; i >= 0; i-- {
		switch x := s.Code[i].(type) {
		// translator/util/ViperWriter.scala, asExpr: s"... $x" prints the case class as Statement(x) or Assumption(x).
		case Statement:
			gobrautil.Violation(fmt.Sprintf("expected pure term, but got Statement(%v)", x.X))
		case Assumption:
			gobrautil.Violation(fmt.Sprintf("expected pure term, but got Assumption(%v)", x.X))
		case Binding:
			w = ast.NewLet(ToVarDecl(x.V), x.E, w, w.Pos(), w.Info(), w.ErrT())
		}
	}
	return w, s.Local, s.Global, otherData
}

// CodeKindCompanion is Scala case object CodeKindCompanion.
type CodeKindCompanion struct{}

func (CodeKindCompanion) OwnKind(point DataKind) (CodeKind, bool) {
	k, ok := point.(CodeKind)
	return k, ok
}

func (CodeKindCompanion) Sum(data []CodeKind) CodeSum {
    sum,_,_:=sumCodeKind(data,false)
    return sum
}

// Actual CodeKindCompanion.sum has four Vector.empty accumulators and
// one ordered foreach. At the selected Outline MemberBlock call only,
// retain the actual global Vector accumulation at each source :+.
// Ordinary projections are unchanged. Unsupported globals remain
// unbound; do not infer vector identity from the final native slice.
func sumCodeKind(data []CodeKind,sourceOutline bool)(CodeSum,ast.ScopedSourceOutlineDeclVector,bool){
    var s CodeSum
    var global ast.ScopedSourceOutlineDeclVector
    known:=sourceOutline
    if sourceOutline{
        global=ast.ScopedSourceOutlineEmptyDeclVector()
        s.sourceOutlineLocal=ast.ScopedSourceOutlineEmptyDeclVector()
        s.sourceOutlineLocalKnown=true
        s.sourceOutlineCodeKnown=true
    }
    for _, d := range data {
		switch x := d.(type) {
		case Global:
			s.Global = append(s.Global, x.X)
            if known{global,known=global.AppendGlobalDecl(x.X)}
		case Local:
			s.Local = append(s.Local, x.X)
            if s.sourceOutlineLocalKnown{
                s.sourceOutlineLocal,s.sourceOutlineLocalKnown=s.sourceOutlineLocal.AppendLocalDecl(x.X)
            }
		case Code:
			s.Code = append(s.Code, x)
            s.appendSourceOutlineCode(x)
		case CodeCollectible:
			s.Collectibles = append(s.Collectibles, x)
		default:
			panic(rt.NewMatchError(d))
		}
    }
    return s,global,known
}

func (CodeKindCompanion) Unsum(s CodeSum) []CodeKind {
	out := make([]CodeKind, 0, len(s.Global)+len(s.Local)+len(s.Code))
	for _, g := range s.Global {
		out = append(out, Global{X: g})
	}
	for _, l := range s.Local {
		out = append(out, Local{X: l})
	}
	for _, c := range s.Code {
		out = append(out, c)
	}
	return out
}

// ---- writers -------------------------------------------------------------------------------------

// Writer is Scala case class Writer[+R](sum: DataContainer[K], res: R).
type Writer[K DataKind, R any] struct {
	Sum DataContainer[K]
	Res R
    sourceMemberVector *sourceMemberVectorReceipt
}

// MemberWriter is Scala type MemberWriter[+R] = MemberLevel.Writer[R].
// Requires Go >= 1.24 for generic type aliases.
type MemberWriter[R any] = Writer[MemberKind, R]

// CodeWriter is Scala type CodeWriter[+R] = CodeLevel.Writer[R].
// Requires Go >= 1.24 for generic type aliases.
type CodeWriter[R any] = Writer[CodeKind, R]

// Map is Writer.map.
func Map[K DataKind, R, Q any](w Writer[K, R], fun func(R) Q) Writer[K, Q] {
	return Writer[K, Q]{Sum: w.Sum, Res: fun(w.Res)}
}

// FlatMap is Writer.flatMap: combines sums left to right, takes the next result.
func FlatMap[K DataKind, R, Q any](w Writer[K, R], fun func(R) Writer[K, Q]) Writer[K, Q] {
	next := fun(w.Res)
	return Writer[K, Q]{Sum: w.Sum.Combine(next.Sum), Res: next.Res,sourceMemberVector:next.sourceMemberVector}
}

// Cut is Writer.cut: returns the result and a unit writer carrying the sum.
func Cut[K DataKind, R any](w Writer[K, R]) (R, Writer[K, Unit]) {
	return w.Res, Writer[K, Unit]{Sum: w.Sum, Res: Unit{}}
}

// ForEachWriter is Writer.foreach: it consumes the value without changing the data.
func ForEachWriter[K DataKind, R any](w Writer[K, R], f func(R)) { f(w.Res) }

// WithFilter is Writer.withFilter: the guard must hold, and the writer is unchanged.
func WithFilter[K DataKind, R any](w Writer[K, R], guard func(R) bool) Writer[K, R] {
	rt.Assert(guard(w.Res), nil)
	return w
}

// FlatRun is Writer.flatRun.
func FlatRun[K DataKind, R any](w Writer[K, R]) ([]DataKind, R) {
	return w.Sum.All(), w.Res
}

// Run is Writer.run: (companion.sum(data), remainder, res).
func Run[K DataKind, S DataSum, R any](comp DataKindCompanion[K, S], w Writer[K, R]) (S, []DataKind, R) {
	return comp.Sum(w.Sum.Data()),w.Sum.Remainder(),w.Res
}

// Collect is Writer.collect: applies f to Collectible data only.
func Collect[K DataKind, R any, Q any](w Writer[K, R], f func(Collectible) (Q, bool)) []Q {
	return CollectData(w.Sum, liftCollectible(f))
}

// Drop is Writer.drop: removes Collectible matches.
func Drop[K DataKind, R any, Q any](w Writer[K, R], f func(Collectible) (Q, bool)) (Writer[K, R], []Q) {
	newSum, collected := DropData(w.Sum, liftCollectible(f))
	return Writer[K, R]{Sum: newSum, Res: w.Res,sourceMemberVector:w.sourceMemberVector}, collected
}

// liftCollectible is Scala f.compose { case c: Collectible => c }.
func liftCollectible[Q any](f func(Collectible) (Q, bool)) func(DataKind) (Q, bool) {
	return func(d DataKind) (Q, bool) {
		c, ok := d.(Collectible)
		if !ok {
			var zero Q
			return zero, false
		}
		return f(c)
	}
}

// Unit writers and sequencing (LeveledViperWriter.unit/create/sequence/option).

// Unit2 builds Writer.unit(res): an empty sum with res.
func UnitWriter[K DataKind, R any](res R) Writer[K, R] {
	return Writer[K, R]{Sum: EmptyContainer[K](), Res: res}
}

// CreateWriter is LeveledViperWriter.create(sum, res) for companion comp.
func CreateWriter[K DataKind, S DataSum, R any](comp DataKindCompanion[K, S], sum []DataKind, res R) Writer[K, R] {
	return Writer[K, R]{Sum: ContainerOf(comp, sum), Res: res}
}

// SequenceWriters is LeveledViperWriter.sequence(ws).
func SequenceWriters[K DataKind, R any](ws []Writer[K, R]) Writer[K, []R] {
	sums := make([]DataContainer[K], 0, len(ws))
	ress := make([]R, 0, len(ws))
	for _, w := range ws {
		sums = append(sums, w.Sum)
		ress = append(ress, w.Res)
	}
	return Writer[K, []R]{Sum: CombineContainers(sums), Res: ress}
}

// Actual selected Vector input to ViperWriter.scala228–231.
// Complete the strict map of fresh Tuple2s before unzip; unzip
// creates two independent result vectors and its outer Tuple2.
// DataContainer.combine remains the existing effect implementation.
func ScopedSourceSequenceWriters[K DataKind,R any](ws internal.SourceDesugarResultVector[Writer[K,R]]) Writer[K,internal.SourceDesugarResultVector[R]]{
    type pair struct{sum DataContainer[K];res R}
    mapped:=make([]*pair,ws.Len())
    for i:=range mapped{w:=ws.At(i);mapped[i]=&pair{w.Sum,w.Res}}
    pairs:=internal.NewSourceDesugarResultVectorFromMappedResult(mapped)
    sums:=make([]DataContainer[K],pairs.Len())
    ress:=make([]R,pairs.Len())
    for i:=range sums{p:=pairs.At(i);sums[i],ress[i]=p.sum,p.res}
    u:=&struct{sums internal.SourceDesugarResultVector[DataContainer[K]];ress internal.SourceDesugarResultVector[R]}{
        internal.NewSourceDesugarResultVectorFromMappedResult(sums),
        internal.NewSourceDesugarResultVectorFromMappedResult(ress),
    }
    return Writer[K,internal.SourceDesugarResultVector[R]]{Sum:CombineContainers(u.sums.Values()),Res:u.ress}
}

// OptionWriter is LeveledViperWriter.option(ws).
func OptionWriter[K DataKind, R any](w *Writer[K, R]) Writer[K, *R] {
	if w == nil {
		return UnitWriter[K, *R](nil)
	}
	return Map(*w, func(r R) *R { return &r })
}

// ---- MemberLevel operations ----------------------------------------------------------------------

// MemberCreate is MemberLevel.create(sum, res).
func MemberCreate[R any](sum []DataKind, res R) MemberWriter[R] {
	return CreateWriter[MemberKind, MemberSum](MemberKindCompanion{}, sum, res)
}

// MemberPure is MemberLevel.pure(w): converts a pure code writer into a member writer.
func MemberPure(w CodeWriter[ast.Exp]) MemberWriter[ast.Exp] {
	codeSum, remainder, r := Run[CodeKind, CodeSum, ast.Exp](CodeKindCompanion{}, w)
	rt.Require(allPure(codeSum.Code), nil)
	newR, _, _, _ := codeSum.AsExpr(r)
	return MemberCreate(remainder, newR)
}

// MemberSplit is MemberLevel.split(w).
func MemberSplit[R any](w CodeWriter[R]) MemberWriter[Pair[R, CodeWriter[Unit]]] {
	codeData, remainder := w.Sum.Split()
	return MemberCreate(remainder, Pair[R, CodeWriter[Unit]]{
		First:  w.Res,
		Second: Writer[CodeKind, Unit]{Sum: codeData, Res: Unit{}},
	})
}

// MemberBlock is MemberLevel.block(w).
func MemberBlock(w CodeWriter[ast.Stmt]) MemberWriter[*ast.Seqn] {
    return memberBlock(w,false)
}

// Actual selected Outline source calls MemberLevel.block at the same
// point, before late trusted/name demands. Retain the actual
// Vector(codeStmt) / accumulated selected global vector in the bounded
// producer branch. Other prior projections remain unbound, not
// retroactively certified as source vector occurrences.
func ScopedSourceOutlineMemberBlock(w CodeWriter[ast.Stmt]) MemberWriter[*ast.Seqn]{
    return memberBlock(w,true)
}
func memberBlock(w CodeWriter[ast.Stmt],sourceOutline bool) MemberWriter[*ast.Seqn]{
    var codeSum CodeSum
    var remainder []DataKind
    var r ast.Stmt
    var globalVector ast.ScopedSourceOutlineDeclVector
    var globalsKnown bool
    if sourceOutline{
        // Actual Writer.run order: sum(data), then remainder, then res.
        codeSum,globalVector,globalsKnown=sumCodeKind(w.Sum.Data(),true)
        remainder,r=w.Sum.Remainder(),w.Res
    }else{
        codeSum,remainder,r=Run[CodeKind,CodeSum,ast.Stmt](CodeKindCompanion{},w)
    }
    codeStmt,globals,_:=codeSum.AsStatementWithBody(r)
    if sourceOutline&&globalsKnown&&globalVector.MatchesGlobalDecls(globals)&&(len(codeSum.Code)==0||ast.ScopedSourceOutlineCodeSumCodeAdmitted(codeStmt)){
        // Actual selected direct body or retained local wrapper.
        // This producer knows singleton Vector and the actual accumulated
        // global Vector, not an arbitrary Seqn.
        if ast.ScopedSourceOutlineMemberBlockChildAdmitted(codeStmt){
            seqn,known:=ast.ScopedSourceOutlineMemberBlockSeqnWithGlobals(codeStmt,globalVector,r.Pos(),r.Info(),r.ErrT())
            if !known{panic(internal.ScopedLookupTableUnavailable{Stage:"source MemberLevel.block retained singleton Vector"})}
            return MemberCreate(remainder,seqn)
        }
    }
    newR:=ast.NewSeqn([]ast.Stmt{codeStmt},globals,r.Pos(),r.Info(),r.ErrT())
    return MemberCreate(remainder,newR)
}

// MemberErrorT is MemberLevel.errorT(errTs*).
func MemberErrorT(errTs ...ErrorTransformer) MemberWriter[Unit] {
	out := make([]DataKind, 0, len(errTs))
	for _, e := range errTs {
		out = append(out, ErrorT{X: e})
	}
	return MemberCreate(out, Unit{})
}

// MemberReasonR is MemberLevel.reasonR(reaTs*).
func MemberReasonR(reaTs ...ReasonTransformer) MemberWriter[Unit] {
	out := make([]DataKind, 0, len(reaTs))
	for _, r := range reaTs {
		out = append(out, ReasonT{X: r})
	}
	return MemberCreate(out, Unit{})
}

// MemberCollect is MemberLevel.collect(collectibles*).
func MemberCollect(collectibles ...MemberCollectible) MemberWriter[Unit] {
	out := make([]DataKind, 0, len(collectibles))
	for _, c := range collectibles {
		out = append(out, c)
	}
	return MemberCreate(out, Unit{})
}

// ---- CodeLevel operations ------------------------------------------------------------------------

// CodeFromMember is CodeLevel.fromMemberLevel(w).
func CodeFromMember[R any](w MemberWriter[R]) CodeWriter[R] {
	return CreateWriter[CodeKind, CodeSum](CodeKindCompanion{}, w.Sum.All(), w.Res)
}

// CodePure is CodeLevel.pure(w): pure code, with let-bindings leaving the expression as remainder.
func CodePure(w CodeWriter[ast.Exp]) CodeWriter[ast.Exp] {
	codeSum, remainder, r := Run[CodeKind, CodeSum, ast.Exp](CodeKindCompanion{}, w)
	rt.Require(allPure(codeSum.Code), nil)
	codeExpr, _, _, remainderAddition := codeSum.AsExpr(r)
	return Writer[CodeKind, ast.Exp]{
		Sum: newDataContainer[CodeKind](nil,appendAll(remainderAddition,remainder)),
		Res: codeExpr,
	}
}

// codeSeqnWith applies a per-writer statement conversion and collects the resulting statements.
func codeSeqnWith[R any](w CodeWriter[R], toStmt func(CodeSum, R) (ast.Stmt, []DataKind), zero func(CodeSum) CodeSum) CodeWriter[ast.Stmt] {
	codeSum, remainder, r := Run[CodeKind, CodeSum, R](CodeKindCompanion{}, w)
	codeStmt, remainderAddition := toStmt(codeSum, r)
	newSum := zero(codeSum)
	return Writer[CodeKind, ast.Stmt]{
		Sum: newDataContainer(CodeKindCompanion{}.Unsum(newSum),appendAll(remainderAddition,remainder)),
		Res: codeStmt,
	}
}

// CodeSeqns is CodeLevel.seqns(ws).
func CodeSeqns(ws []CodeWriter[ast.Stmt]) CodeWriter[*ast.Seqn] {
	seqs := make([]CodeWriter[ast.Stmt], 0, len(ws))
	for _, w := range ws {
		seqs = append(seqs, CodeSeqn(w))
	}
	s := SequenceWriters(seqs)
	return Map(s, func(stmts []ast.Stmt) *ast.Seqn { return ast.NewSeqn(stmts, nil, ast.NoPosition, ast.NoInfo, ast.NoTrafos) })
}

// Actual source CodeLevel.seqns ws.map(seqn), then actual sequence,
// then the source result Vector/empty declarations Seqn constructor.
// Each per-writer seqn retains source CodeSum wrapper at its real site;
// unsupported results remain ordinary unbound projection.
func ScopedSourceControlSeqns(ws []CodeWriter[ast.Stmt]) CodeWriter[*ast.Seqn]{
    seqs:=make([]CodeWriter[ast.Stmt],0,len(ws))
    allKnown:=true
    for _,w:=range ws{
        cs,_,_:=sumCodeKind(w.Sum.Data(),true)
        remainder,r:=w.Sum.Remainder(),w.Res
        codeStmt,_,remainderAddition:=cs.AsStatementWithBody(r)
        // A nonempty actual Code vector must produce its retained
        // source wrapper, never a direct result after skipped native
        // Code projection. Keep prior unbound whole result otherwise.
        if len(cs.Code)>0&&!ast.ScopedSourceOutlineCodeSumCodeAdmitted(codeStmt){allKnown=false}
        // Original codeSum.copy(local=Vector.empty,code=Vector.empty),
        // unsum and original remainderAddition ++ remainder.
        newSum:=CodeSum{Global:cs.Global,Collectibles:cs.Collectibles}
        seqs=append(seqs,Writer[CodeKind,ast.Stmt]{
            Sum:newDataContainer(CodeKindCompanion{}.Unsum(newSum),appendAll(remainderAddition,remainder)),
            Res:codeStmt,
        })
    }
    seq:=SequenceWriters(seqs)
    return Map(seq,func(stmts []ast.Stmt)*ast.Seqn{
        if allKnown{
            if result,known:=ast.ScopedSourceControlSeqnsSeqn(stmts);known{return result}
        }
        return ast.NewSeqn(stmts,nil,ast.NoPosition,ast.NoInfo,ast.NoTrafos)
    })
}

// Actual selected DefaultMethod result-init cl.seqns: retain original
// ws Vector, complete each actual seqn callback, then strict source
// Writer.sequence map/unzip and original result Vec constructor.
func ScopedSourceDefaultMethodInitSeqns(ws internal.SourceDesugarResultVector[CodeWriter[ast.Stmt]])CodeWriter[*ast.Seqn]{
    seqs:=make([]CodeWriter[ast.Stmt],ws.Len())
    for i:=range seqs{
        w:=ws.At(i)
        cs,_,_:=sumCodeKind(w.Sum.Data(),true)
        remainder,r:=w.Sum.Remainder(),w.Res
        codeStmt,_,remainderAddition:=cs.AsStatementWithBody(r)
        if len(cs.Code)>0&&!ast.ScopedSourceOutlineCodeSumCodeAdmitted(codeStmt){panic(internal.ScopedLookupTableUnavailable{Stage:"actual default method initialization CodeSum"})}
        newSum:=CodeSum{Global:cs.Global,Collectibles:cs.Collectibles}
        seqs[i]=Writer[CodeKind,ast.Stmt]{Sum:newDataContainer(CodeKindCompanion{}.Unsum(newSum),appendAll(remainderAddition,remainder)),Res:codeStmt}
    }
    seq:=ScopedSourceSequenceWriters(internal.NewSourceDesugarResultVectorFromMappedResult(seqs))
    return Map(seq,func(stmts internal.SourceDesugarResultVector[ast.Stmt])*ast.Seqn{
        result,known:=ast.ScopedSourceNewDefaultMethodInitSeqn(stmts.SourceEffects())
        if !known{panic(internal.ScopedLookupTableUnavailable{Stage:"actual default method initialization Seqn source"})}
        return result
    })
}

// CodeSeqn is CodeLevel.seqn(w).
func CodeSeqn(w CodeWriter[ast.Stmt]) CodeWriter[ast.Stmt] {
	return codeSeqnWith(w,
		func(cs CodeSum, r ast.Stmt) (ast.Stmt, []DataKind) {
			stmt, _, rem := cs.AsStatementWithBody(r)
			return stmt, rem
		},
		func(cs CodeSum) CodeSum { return CodeSum{Global: cs.Global, Collectibles: cs.Collectibles} },
	)
}

// CodeSeqnUnits is CodeLevel.seqnUnits(ws).
func CodeSeqnUnits(ws []CodeWriter[Unit]) CodeWriter[*ast.Seqn] {
	seqs := make([]CodeWriter[ast.Stmt], 0, len(ws))
	for _, w := range ws {
		seqs = append(seqs, CodeSeqnUnit(w))
	}
	s := SequenceWriters(seqs)
	return Map(s, func(stmts []ast.Stmt) *ast.Seqn { return ast.NewSeqn(stmts, nil, ast.NoPosition, ast.NoInfo, ast.NoTrafos) })
}

// CodeSeqnUnit is CodeLevel.seqnUnit(w).
func CodeSeqnUnit(w CodeWriter[Unit]) CodeWriter[ast.Stmt] {
	return codeSeqnWith(w,
		func(cs CodeSum, _ Unit) (ast.Stmt, []DataKind) {
			stmt, _, rem := cs.AsStatement()
			return stmt, rem
		},
		func(cs CodeSum) CodeSum { return CodeSum{Global: cs.Global, Collectibles: cs.Collectibles} },
	)
}

// Actual selected While condition/invariant unit writer path. Preserve
// source sum/asStatement, zero local/code unsum and remainder order.
func ScopedSourceControlCodeSeqnUnit(w CodeWriter[Unit])CodeWriter[ast.Stmt]{
    cs,_,_:=sumCodeKind(w.Sum.Data(),true)
    remainder:=w.Sum.Remainder()
    codeStmt,_,remainderAddition:=cs.AsStatement()
    newSum:=CodeSum{Global:cs.Global,Collectibles:cs.Collectibles}
    return Writer[CodeKind,ast.Stmt]{
        Sum:newDataContainer(CodeKindCompanion{}.Unsum(newSum),appendAll(remainderAddition,remainder)),
        Res:codeStmt,
    }
}
func ScopedSourceControlCodeSeqnUnits(ws []CodeWriter[Unit])CodeWriter[*ast.Seqn]{
    seqs:=make([]CodeWriter[ast.Stmt],0,len(ws))
    for _,w:=range ws{seqs=append(seqs,ScopedSourceControlCodeSeqnUnit(w))}
    seq:=SequenceWriters(seqs)
    return Map(seq,func(stmts []ast.Stmt)*ast.Seqn{
        if result,known:=ast.ScopedSourceControlSeqnUnitsSeqn(stmts);known{return result}
        return ast.NewSeqn(stmts,nil,ast.NoPosition,ast.NoInfo,ast.NoTrafos)
    })
}

// CodeBlock is CodeLevel.block(w).
func CodeBlock(w CodeWriter[ast.Stmt]) CodeWriter[*ast.Seqn] {
	codeSum, remainder, r := Run[CodeKind, CodeSum, ast.Stmt](CodeKindCompanion{}, w)
	codeStmt, global, remainderAddition := codeSum.AsStatementWithBody(r)
	newR := ast.NewSeqn([]ast.Stmt{codeStmt}, global, r.Pos(), r.Info(), r.ErrT())
	return Writer[CodeKind, *ast.Seqn]{
		Sum: newDataContainer[CodeKind](nil,appendAll(remainderAddition,remainder)),
		Res: newR,
	}
}

// Actual selected ControlEncoding Block code-level block. Run the
// real source sum and asStatement before evaluating r metadata. The
// direct code/local-empty arm can wrap its retained source control
// body and actual globals; all other prior projections stay unbound.
func ScopedSourceControlCodeBlock(w CodeWriter[ast.Stmt]) CodeWriter[*ast.Seqn]{
    codeSum,globals,known:=sumCodeKind(w.Sum.Data(),true)
    remainder,r:=w.Sum.Remainder(),w.Res
    codeStmt,global,remainderAddition:=codeSum.AsStatementWithBody(r)
    var newR *ast.Seqn
    if known&&len(codeSum.Code)==0&&len(codeSum.Local)==0&&globals.MatchesGlobalDecls(global)&&ast.ScopedSourceControlBodyAdmitted(codeStmt){
        var admitted bool
        newR,admitted=ast.ScopedSourceControlBlockSeqn(codeStmt,globals,r.Pos(),r.Info(),r.ErrT())
        if !admitted{panic(internal.ScopedLookupTableUnavailable{Stage:"source CodeLevel.block retained control Vector"})}
    }else{
        newR=ast.NewSeqn([]ast.Stmt{codeStmt},global,r.Pos(),r.Info(),r.ErrT())
    }
    return Writer[CodeKind,*ast.Seqn]{Sum:newDataContainer[CodeKind](nil,appendAll(remainderAddition,remainder)),Res:newR}
}

// Actual selected MethodBody CodeLevel.block, distinct from the
// ordinary ControlEncoding.Block producer. Original run/asStatement
// then r metadata; only direct known source body+globals are marked.
func ScopedSourceMethodBodyCodeBlock(w CodeWriter[ast.Stmt]) CodeWriter[*ast.Seqn]{
    codeSum,globals,known:=sumCodeKind(w.Sum.Data(),true)
    remainder,r:=w.Sum.Remainder(),w.Res
    codeStmt,global,remainderAddition:=codeSum.AsStatementWithBody(r)
    var newR *ast.Seqn
    if known&&len(codeSum.Code)==0&&len(codeSum.Local)==0&&globals.MatchesGlobalDecls(global)&&ast.ScopedSourceMethodBodyInnerAdmitted(codeStmt){
        var admitted bool
        newR,admitted=ast.ScopedSourceMethodBodyBlockSeqn(codeStmt,globals,r.Pos(),r.Info(),r.ErrT())
        if !admitted{panic(internal.ScopedLookupTableUnavailable{Stage:"source MethodBody CodeLevel.block retained Vector"})}
    }else{
        newR=ast.NewSeqn([]ast.Stmt{codeStmt},global,r.Pos(),r.Info(),r.ErrT())
    }
    return Writer[CodeKind,*ast.Seqn]{Sum:newDataContainer[CodeKind](nil,appendAll(remainderAddition,remainder)),Res:newR}
}

// CodeSplit is CodeLevel.split(w).
func CodeSplit[R any](w CodeWriter[R]) CodeWriter[Pair[CodeWriter[Unit], R]] {
	codeData, remainder := w.Sum.Split()
	return CreateWriter[CodeKind, CodeSum](CodeKindCompanion{}, remainder, Pair[CodeWriter[Unit], R]{
		First:  Writer[CodeKind, Unit]{Sum: codeData, Res: Unit{}},
		Second: w.Res,
	})
}

// CodeWrite is CodeLevel.write(stmts*): emits Viper statements.
func CodeWrite(stmts ...ast.Stmt) CodeWriter[Unit] {
	out := make([]DataKind, 0, len(stmts))
	for _, s := range stmts {
		out = append(out, Statement{X: s})
	}
	return CreateWriter[CodeKind, CodeSum](CodeKindCompanion{}, out, Unit{})
}

// CodeAssume is CodeLevel.assume(cond*): emits Viper assumptions.
func CodeAssume(conds ...ast.Exp) CodeWriter[Unit] {
	out := make([]DataKind, 0, len(conds))
	for _, c := range conds {
		out = append(out, Assumption{X: c})
	}
	return CreateWriter[CodeKind, CodeSum](CodeKindCompanion{}, out, Unit{})
}

// CodeBind is CodeLevel.bind(lhs, rhs): a pure let-binding usable in expressions.
func CodeBind(lhs *ast.LocalVar, rhs ast.Exp) CodeWriter[Unit] {
	return CreateWriter[CodeKind, CodeSum](CodeKindCompanion{}, []DataKind{Binding{V: lhs, E: rhs}}, Unit{})
}

// CodeBindFresh is CodeLevel.bind(r)(ctx): binds r to a fresh local variable and returns it.
func CodeBindFresh(r ast.Exp, ctx CodeContext) CodeWriter[*ast.LocalVar] {
	name := freshName(ctx)
	z := ast.NewLocalVar(name, r.Typ(), r.Pos(), r.Info(), r.ErrT())
	local := CodeLocal(ToVarDecl(z))
	bnd := CodeBind(z, r)
	return Writer[CodeKind, *ast.LocalVar]{Sum: local.Sum.Combine(bnd.Sum), Res: z}
}

// CodeBindExpr is CodeLevel.bind(e: in.Expr)(ctx): binds the translated value of e to a fresh local.
func CodeBindExpr(e internal.Expr, ctx CodeContext) CodeWriter[*internal.LocalVar] {
	src := e.GetInfo()
	z := internal.NewLocalVar(freshName(ctx), e.GetTyp(), src)
	vprZ := ctx.Variable(z)
	rhs := ctx.Value(e)
	loc := CodeLocal(vprZ)
	bnd := CodeBind(vprZ.LocalVar(), rhs.Res)
	return Writer[CodeKind, *internal.LocalVar]{
		Sum: rhs.Sum.Combine(loc.Sum.Combine(bnd.Sum)),
		Res: z,
	}
}

// CodeAssertExp is CodeLevel.assert(cond, exp, reasonT)(ctx): returns exp, asserting cond (expression form).
func CodeAssertExp(cond ast.Exp, exp ast.Exp, reasonT ReasonFn, ctx CodeContext) CodeWriter[ast.Exp] {
	if _, ok := cond.(*ast.TrueLit); ok {
		return UnitWriter[CodeKind](exp)
	}
	res, errT := ctx.Condition().AssertCond(cond, exp, reasonT)
	return Map(ErrorTWriter(errT), func(Unit) ast.Exp { return res })
}

// ErrorTWriter is an errorT(errT) writer used for chaining (Scala `errorT(errT).map(...)`).
func ErrorTWriter(errTs ...ErrorTransformer) CodeWriter[Unit] {
	return CodeErrorT(errTs...)
}

// Only the actual retained ContextImpl from the selected Programs owner
// implements this witness in the native source graph. Ordinary contexts
// and the original context-free APIs retain their existing law.
func sourceWriterCausedBy(ctx any) bool {
    owner,ok:=ctx.(interface{ScopedSourceWriterCausedBy() bool})
    return ok && owner.ScopedSourceWriterCausedBy()
}
func writerCausedBy(err ast.ErrorMessage,node interface{ast.Node;ast.Positioned},sourceMode bool)bool{
    if sourceMode{return reporting.ScopedSourceCausedBy(err,node)}
    return reporting.CausedBy(err,node)
}

// CodeFuncAppPrecondition is CodeLevel.funcAppPrecondition(call, reasonT): expression form.
func CodeFuncAppPrecondition(call *ast.FuncApp, reasonT ReasonFn) CodeWriter[ast.Exp] {
    return codeFuncAppPrecondition(call,reasonT,false)
}

// CodeFuncAppPreconditionInContext retains the actual source-mode selection at creation.
// The ordinary public Writer entry remains the original nil-mode law.
func CodeFuncAppPreconditionInContext(ctx any,call *ast.FuncApp, reasonT ReasonFn) CodeWriter[ast.Exp] {
    return codeFuncAppPrecondition(call,reasonT,sourceWriterCausedBy(ctx))
}

func codeFuncAppPrecondition(call *ast.FuncApp, reasonT ReasonFn,sourceMode bool) CodeWriter[ast.Exp] {
	w := CodeErrorT(func(e ast.VerificationError) (reporting.VerificationError, bool) {
		pre, ok := e.(*ast.PreconditionInAppFalse)
		if !ok {
			return nil, false
		}
		info, ok := reporting.Source(pre.OffendingNode())
		if !ok {
			return nil, false
		}
		reason := pre.Reason()
		if !writerCausedBy(pre, call,sourceMode) {
			return nil, false
		}
		return reasonT(info, reason), true
	})
	return Map(w, func(Unit) ast.Exp { return call })
}

// CodeAssertStmt is CodeLevel.assert(cond, reasonT): emits an assert statement.
func CodeAssertStmt(cond ast.Exp, reasonT ReasonFn) CodeWriter[Unit] {
    return codeAssertStmt(cond,reasonT,false)
}

// CodeAssertStmtInContext retains the actual source-mode selection at creation.
// The ordinary public Writer entry remains the original nil-mode law.
func CodeAssertStmtInContext(ctx any,cond ast.Exp, reasonT ReasonFn) CodeWriter[Unit] {
    return codeAssertStmt(cond,reasonT,sourceWriterCausedBy(ctx))
}

func codeAssertStmt(cond ast.Exp, reasonT ReasonFn,sourceMode bool) CodeWriter[Unit] {
	res := ast.NewAssert(cond, cond.Pos(), cond.Info(), cond.ErrT())
	return FlatMap(CodeWrite(res), func(Unit) CodeWriter[Unit] {
		return CodeErrorT(func(e ast.VerificationError) (reporting.VerificationError, bool) {
			af, ok := e.(*ast.AssertFailed)
			if !ok {
				return nil, false
			}
			info, ok := reporting.Source(af.OffendingNode())
			if !ok {
				return nil, false
			}
			reason := af.Reason()
			if !writerCausedBy(af, res,sourceMode) {
				return nil, false
			}
			return reasonT(info, reason), true
		})
	})
}

// CodeAssertWithDefaultReason is CodeLevel.assertWithDefaultReason(cond, error).
func CodeAssertWithDefaultReason(cond ast.Exp, errorFn func(VerifierInfo) reporting.VerificationError) CodeWriter[Unit] {
    return codeAssertWithDefaultReason(cond,errorFn,false)
}

// CodeAssertWithDefaultReasonInContext retains the actual source-mode selection at creation.
// The ordinary public Writer entry remains the original nil-mode law.
func CodeAssertWithDefaultReasonInContext(ctx any,cond ast.Exp, errorFn func(VerifierInfo) reporting.VerificationError) CodeWriter[Unit] {
    return codeAssertWithDefaultReason(cond,errorFn,sourceWriterCausedBy(ctx))
}

func codeAssertWithDefaultReason(cond ast.Exp, errorFn func(VerifierInfo) reporting.VerificationError,sourceMode bool) CodeWriter[Unit] {
	res := ast.NewAssert(cond, cond.Pos(), cond.Info(), cond.ErrT())
	return FlatMap(CodeWrite(res), func(Unit) CodeWriter[Unit] {
		return CodeErrorT(func(e ast.VerificationError) (reporting.VerificationError, bool) {
			af, ok := e.(*ast.AssertFailed)
			if !ok {
				return nil, false
			}
			info, ok := reporting.Source(af.OffendingNode())
			if !ok {
				return nil, false
			}
			reason := af.Reason()
			if !writerCausedBy(af, res,sourceMode) {
				return nil, false
			}
			return errorFn(info).DueTo(reporting.DefaultTranslate(reason)), true
		})
	})
}

// CodeExhale is CodeLevel.exhale(cond, reasonT).
func CodeExhale(cond ast.Exp, reasonT ReasonFn) CodeWriter[Unit] {
    return codeExhale(cond,reasonT,false)
}

// CodeExhaleInContext retains the actual source-mode selection at creation.
// The ordinary public Writer entry remains the original nil-mode law.
func CodeExhaleInContext(ctx any,cond ast.Exp, reasonT ReasonFn) CodeWriter[Unit] {
    return codeExhale(cond,reasonT,sourceWriterCausedBy(ctx))
}

func codeExhale(cond ast.Exp, reasonT ReasonFn,sourceMode bool) CodeWriter[Unit] {
	res := ast.NewExhale(cond, cond.Pos(), cond.Info(), cond.ErrT())
	return FlatMap(CodeWrite(res), func(Unit) CodeWriter[Unit] {
		return CodeErrorT(func(e ast.VerificationError) (reporting.VerificationError, bool) {
			ef, ok := e.(*ast.ExhaleFailed)
			if !ok {
				return nil, false
			}
			info, ok := reporting.Source(ef.OffendingNode())
			if !ok {
				return nil, false
			}
			reason := ef.Reason()
			if !writerCausedBy(ef, res,sourceMode) {
				return nil, false
			}
			return reasonT(info, reason), true
		})
	})
}

// CodeExhaleWithDefaultReason is CodeLevel.exhaleWithDefaultReason(cond, error).
func CodeExhaleWithDefaultReason(cond ast.Exp, errorFn func(VerifierInfo) reporting.VerificationError) CodeWriter[Unit] {
    return codeExhaleWithDefaultReason(cond,errorFn,false)
}

// CodeExhaleWithDefaultReasonInContext retains the actual source-mode selection at creation.
// The ordinary public Writer entry remains the original nil-mode law.
func CodeExhaleWithDefaultReasonInContext(ctx any,cond ast.Exp, errorFn func(VerifierInfo) reporting.VerificationError) CodeWriter[Unit] {
    return codeExhaleWithDefaultReason(cond,errorFn,sourceWriterCausedBy(ctx))
}

func codeExhaleWithDefaultReason(cond ast.Exp, errorFn func(VerifierInfo) reporting.VerificationError,sourceMode bool) CodeWriter[Unit] {
	res := ast.NewExhale(cond, cond.Pos(), cond.Info(), cond.ErrT())
	return FlatMap(CodeWrite(res), func(Unit) CodeWriter[Unit] {
		return CodeErrorT(func(e ast.VerificationError) (reporting.VerificationError, bool) {
			ef, ok := e.(*ast.ExhaleFailed)
			if !ok {
				return nil, false
			}
			info, ok := reporting.Source(ef.OffendingNode())
			if !ok {
				return nil, false
			}
			reason := ef.Reason()
			if !writerCausedBy(ef, res,sourceMode) {
				return nil, false
			}
			return errorFn(info).DueTo(reporting.DefaultTranslate(reason)), true
		})
	})
}

// CodeLocal is CodeLevel.local(locals*).
func CodeLocal(locals ...ast.Declaration) CodeWriter[Unit] {
	out := make([]DataKind, 0, len(locals))
	for _, l := range locals {
		out = append(out, Local{X: l})
	}
	return CreateWriter[CodeKind, CodeSum](CodeKindCompanion{}, out, Unit{})
}

// CodeGlobal is CodeLevel.global(globals*).
func CodeGlobal(globals ...ast.Declaration) CodeWriter[Unit] {
	out := make([]DataKind, 0, len(globals))
	for _, g := range globals {
		out = append(out, Global{X: g})
	}
	return CreateWriter[CodeKind, CodeSum](CodeKindCompanion{}, out, Unit{})
}

// CodeErrorT is CodeLevel.errorT(errTs*). ErrorT is not a CodeKind, so it lands in the remainder.
func CodeErrorT(errTs ...ErrorTransformer) CodeWriter[Unit] {
	out := make([]DataKind, 0, len(errTs))
	for _, e := range errTs {
		out = append(out, ErrorT{X: e})
	}
	return CreateWriter[CodeKind, CodeSum](CodeKindCompanion{}, out, Unit{})
}

// CodeReasonR is CodeLevel.reasonR(reaTs*).
func CodeReasonR(reaTs ...ReasonTransformer) CodeWriter[Unit] {
	out := make([]DataKind, 0, len(reaTs))
	for _, r := range reaTs {
		out = append(out, ReasonT{X: r})
	}
	return CreateWriter[CodeKind, CodeSum](CodeKindCompanion{}, out, Unit{})
}

// CodeCollect is CodeLevel.collect(collectibles*).
func CodeCollect(collectibles ...Collectible) CodeWriter[Unit] {
	out := make([]DataKind, 0, len(collectibles))
	for _, c := range collectibles {
		out = append(out, c)
	}
	return CreateWriter[CodeKind, CodeSum](CodeKindCompanion{}, out, Unit{})
}

// CodeContext is the consumer-side view of translator/context.Context used by this file.
// Declared here (not imported) to avoid the cycle context -> util -> context.
type CodeContext interface {
	FreshNames() FreshNameSource
	Condition() conditions.Conditions
	Variable(x internal.BodyVar) *ast.LocalVarDecl
	Value(x internal.Expr) CodeWriter[ast.Exp]
}

// FreshNameSource has the same contract as the translator’s fresh name iterator.
type FreshNameSource = interface {
	Next() (string, bool)
	HasNext() bool
	GetValue() int
}

// ---- helpers -------------------------------------------------------------------------------------

// freshName draws the next fresh name; the Scala code assumes the iterator is non-exhausted.
func freshName(ctx CodeContext) string {
	name, ok := ctx.FreshNames().Next()
	if !ok {
		gobrautil.Violation("fresh name iterator exhausted")
	}
	return name
}

// allPure reports whether all code is pure (Scala codeSum.code.forall(_.isPure)).
func allPure(code []Code) bool {
	for _, c := range code {
		if !c.IsPure() {
			return false
		}
	}
	return true
}

// asDataKinds converts a typed slice to []DataKind, preserving order.
func asDataKinds[K DataKind](xs []K) []DataKind {
	out := make([]DataKind, 0, len(xs))
	for _, x := range xs {
		out = append(out, x)
	}
	return out
}

// appendAll is Scala ++ on slices, always returning a fresh slice.
func appendAll[T any](a, b []T) []T {
	out := make([]T, 0, len(a)+len(b))
	out = append(out, a...)
	return append(out, b...)
}
