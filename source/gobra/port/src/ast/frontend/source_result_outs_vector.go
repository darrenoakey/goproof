// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala876, ParseTreeTranslator.scala
// (369–390, 438–448), GhostLessPrinter.scala47–50, GoifyingPrinter.scala72–75, Kiama Comparison.scala26–44
// and RewriterCore.scala676–695. Concrete PResult.Outs, PFunctionType.Args
// PDomainFunction.Args, PMPredicateSig.Args, both predicate declaration Args
// PClosureSpecDecl.Args, PMethodImplementationProof.Args, PMethodSig.Args,
// PFunctionDecl.Args, PMethodDecl.Args and PClosureDecl.Args retain the same source parameter Vector type.
// PFunctionLit retains the declaration cell in its derived body value.
// The signature producer retains its final flattened cell; other declaration
// fields and the shared native WithArguments projection are not yet migrated.
package frontend

// SourceParameterVector is the identical retained parameter representation,
// not another Vector allocation or position key.
type SourceParameterVector = SourceResultOutsVector

// The signature's final flatten builds a fresh nonempty Vector after result.
func NewSourceParameterVectorFromSignatureFlatten(values []PParameter) SourceParameterVector {
    return newSourceResultOutsVectorResult(values)
}

// The actual predicate signature and declarations consume a fresh flattened
// parameter result, unpositioned, and retains its cell.
func NewSourceParameterVectorFromPredicateFlatten(values []PParameter) SourceParameterVector {
    return newSourceResultOutsVectorResult(values)
}

type SourceResultOutsVector struct {
    cell *sourceAstVectorCell
}

type sourceResultOutsVectorRepresentationUnavailable struct{}
func (*sourceResultOutsVectorRepresentationUnavailable) Error() string {
    return "unresolved result-parameter source Vector representation"
}
func (v SourceResultOutsVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceResultOutsVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual result flatten, singleton and filter and changed allIterable
// builder result are fresh when nonempty, otherwise shared Vector0.
func newSourceResultOutsVectorResult(values []PParameter) SourceResultOutsVector {
    if len(values)==0 { return SourceResultOutsVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceResultOutsVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceResultOutsVector{cell:&sourceAstVectorCell{elements:elements}}
}
func NewSourceResultOutsVectorFromMapped(values []PParameter) SourceResultOutsVector {
    return newSourceResultOutsVectorResult(values)
}
func NewSourceResultOutsVectorFromBuilderResult(values []PParameter) SourceResultOutsVector {
    return newSourceResultOutsVectorResult(values)
}
// Scala Vector.filterImpl (134–187): Vector0 and fully accepted Vector1
// retain their object; every BigVector path returns a builder result.
func (v SourceResultOutsVector) Filter(pred func(PParameter) bool) SourceResultOutsVector {
    values:=v.Values()
    accepted:=make([]PParameter,0,len(values))
    for _,value:=range values { if pred(value) { accepted=append(accepted,value) } }
    if len(values)<=32 && len(accepted)==len(values) { return v }
    return newSourceResultOutsVectorResult(accepted)
}
func (v SourceResultOutsVector) Len() int { return len(v.sourceCell().elements) }
func (v SourceResultOutsVector) At(i int) PParameter {
    element:=v.sourceCell().elements[i]
    if element==nil { return nil }
    value,ok:=element.(PParameter)
    if !ok { panic(&sourceResultOutsVectorRepresentationUnavailable{}) }
    return value
}
func (v SourceResultOutsVector) Values() []PParameter {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PParameter,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PParameter)
        if !ok { panic(&sourceResultOutsVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}
func SourceResultOutsVectorElements(v any) ([]PParameter,bool) {
    vector,ok:=v.(SourceResultOutsVector)
    if !ok { return nil,false }
    return vector.Values(),true
}

// Scala Vector.drop calls slice(n,length). Empty result is canonical;
// full range retains the old Vector, proper nonempty suffix is fresh.
func(v SourceResultOutsVector)ScopedSourceDrop(n int)SourceResultOutsVector{
    length:=v.Len()
    lo:=max(n,0)
    if length<=lo{return SourceResultOutsVector{cell:sourceAstVector0}}
    if lo==0{return v}
    values:=make([]PParameter,length-lo)
    for i:=range values{values[i]=v.At(lo+i)}
    return newSourceResultOutsVectorResult(values)
}

// Actual selected immutable Vector ++ another known-size Vector. Empty
// right/left reuse existing receiver/operand; otherwise the resulting
// nonempty outer Vector is fresh, with original retained parameter refs.
// Only the selected body vals and immediate source consumer use this law.
func(v SourceResultOutsVector)ScopedSourceConcat(other SourceResultOutsVector)SourceResultOutsVector{
    right:=other.Len()
    if right==0{return v}
    left:=v.Len()
    if left==0{return other}
    if int64(left)+int64(right)>int64(1<<31-1){panic(&sourceResultOutsVectorRepresentationUnavailable{})}
    values:=make([]PParameter,0,left+right)
    for i:=0;i<left;i++{values=append(values,v.At(i))}
    for i:=0;i<right;i++{values=append(values,other.At(i))}
    return newSourceResultOutsVectorResult(values)
}

// Scala Vector.dropRight uses slice(0,length-n). Canonical empty, unchanged
// full receiver, or fresh nonempty proper prefix of the actual parameter Vec.
func(v SourceResultOutsVector)ScopedSourceDropRight(n int)SourceResultOutsVector{
    length:=v.Len()
    hi:=max(length-max(n,0),0)
    if hi==0{return SourceResultOutsVector{cell:sourceAstVector0}}
    if hi==length{return v}
    values:=make([]PParameter,hi)
    for i:=range values{values[i]=v.At(i)}
    return newSourceResultOutsVectorResult(values)
}
