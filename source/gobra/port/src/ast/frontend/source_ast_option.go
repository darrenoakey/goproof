// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Option.scala (144–185, 618–627),
// Kiama 2.3.0 Comparison.scala (26–41), and Gobra's covariant Option
// projection at Desugar.scala 1028, 1633, 1638, 1651, 1666, 1817, 1906.
// Source-only migration: actual label, composite-key, optional statement,
// optional identifier, invocation spec, declaration type, loop measure, slice-bound, termination-condition, predicate-body, and predicate-argument Option elements, and body-pair Options are admitted; other legacy Option fields remain.
package frontend

import "gobra-direct/viper/deps/sourceoption"

// Same actual erased Option object under the frontend typed wrapper.
// Preserve the concrete frontend named type for every existing parser
// field and the private sourceCell method for actual weak position keys.
type sourceAstOptionCell = sourceoption.Cell
type sourceAstOptionRepresentationUnavailable = sourceoption.RepresentationUnavailable
type SourceAstOption[V any] struct{owner sourceoption.Option[V]}
func(o SourceAstOption[V])sourceCell()*sourceAstOptionCell{return o.owner.Cell()}
func NewSourceAstNone[V any]()SourceAstOption[V]{return SourceAstOption[V]{owner:sourceoption.None[V]()}}
func NewSourceAstSome[V any](value V)SourceAstOption[V]{return SourceAstOption[V]{owner:sourceoption.Some(value)}}
func(o SourceAstOption[V])SourceOptionPositionKey(){}
func(o SourceAstOption[V])IsEmpty()bool{return o.owner.IsEmpty()}
func(o SourceAstOption[V])IsDefined()bool{return o.owner.IsDefined()}
func(o SourceAstOption[V])Get()V{return o.owner.Get()}

// Actual source identity shared across the two selected covariance
// views. No native underlying-type conversions or new Option object.
func WidenSourceStatementOption[S PStatement](o SourceAstOption[S])SourceAstOption[PStatement]{
    v,known:=sourceoption.CovariantView[S,PStatement](o.owner)
    if !known{panic(&sourceAstOptionRepresentationUnavailable{})}
    return SourceAstOption[PStatement]{owner:v}
}
func WidenSourceGhostLoopOption(o SourceAstOption[PSimpleStmt])SourceAstOption[PNode]{
    v,known:=sourceoption.CovariantView[PSimpleStmt,PNode](o.owner)
    if !known{panic(&sourceAstOptionRepresentationUnavailable{})}
    return SourceAstOption[PNode]{owner:v}
}
func SourceAstOptionKnown[A any](o SourceAstOption[A])bool{return o.owner.Known()}
func SameSourceAstOption[A,B any](a SourceAstOption[A],b SourceAstOption[B])bool{return sourceoption.Same(a.owner,b.owner)}

// Actual lower source owner view; the shared Silver constructor can
// retain this same Option object without importing the frontend.
func(o SourceAstOption[V])LowerSourceOption()sourceoption.Option[V]{
    if !o.owner.Known(){panic(&sourceAstOptionRepresentationUnavailable{})}
    return o.owner
}

// Only these actual parser field domains and the statement covariance view
// are currently migrated.
// The private method returns the actual erased cell for either typed view.
type retainedAstNodeOptionView interface {
    sourceCell() *sourceAstOptionCell
    SourceAstOptionProductChildren() []any
}
func retainedAstNodeOption(v any) (retainedAstNodeOptionView,bool) {
    switch o:=v.(type) {
    case SourceAstOption[*PLabelUse]: return o,true
    case SourceAstOption[PCompositeKey]: return o,true
    case SourceAstOption[*PIdnDef]: return o,true
    case SourceAstOption[*PClosureSpecInstance]: return o,true
    case SourceAstOption[PType]: return o,true
    case SourceAstOption[PTerminationMeasure]: return o,true
    case SourceAstOption[PExpression]: return o,true
    case SourceAstOption[*SourceBodyPair]: return o,true
    case SourceAstOption[PSimpleStmt]: return o,true
    case SourceAstOption[*PBlock]: return o,true
    case SourceAstOption[PStatement]:
        // This is the covariant view of an admitted simple-statement or
        // block Option, not a claim about other PStatement producers.
        if !o.IsEmpty() {
            switch o.Get().(type) {
            case nil,PSimpleStmt,*PBlock:
            default: panic(&sourceAstOptionRepresentationUnavailable{})
            }
        }
        return o,true
    default: return nil,false
    }
}
func IsRetainedSourceAstNodeOption(v any) bool { _,ok:=retainedAstNodeOption(v); return ok }
func SameRetainedSourceAstNodeOptions(a,b any) (same,handled bool) {
    left,lok:=retainedAstNodeOption(a)
    right,rok:=retainedAstNodeOption(b)
    if !lok&&!rok { return false,false }
    if !lok||!rok { return false,true }
    return left.sourceCell()==right.sourceCell(),true
}
func SourceAstNodeOptionProduct(v any) ([]any,bool) {
    o,ok:=retainedAstNodeOption(v)
    if !ok { return nil,false }
    return o.SourceAstOptionProductChildren(),true
}

// SourceAstOptionProductChildren is the source case-class/object product
// projection: Some has exactly its one value, None has none. A fresh view of
// the product fields does not confer Vector/Iterator occurrence identity.
func (o SourceAstOption[V]) SourceAstOptionProductChildren() []any {
    return o.owner.ProductChildren()
}
