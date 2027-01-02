// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Option.scala (144–185, 618–627),
// Kiama 2.3.0 Comparison.scala (26–41), and Gobra's covariant Option
// projection at Desugar.scala 1028, 1633, 1638, 1651, 1666, 1817, 1906.
// Source-only migration: actual label, composite-key, optional statement,
// optional identifier, invocation spec, declaration type, loop measure, slice-bound, termination-condition, predicate-body, and predicate-argument Option elements, and body-pair Options are admitted; other legacy Option fields remain.
// Shared lower immutable Option object for actual Gobra frontend and
// Silver constructor views. No dependency on the Gobra frontend.
package sourceoption

import(
    "reflect"
    "gobra-direct/viper/rt"
)
// Cell is the actual erased source Option object. It has no public
// constructor from a cell to an Option, and its product value is
// private. Frontend retained weak positions still key this same object.
// A copied/overwritten exported Cell cannot impersonate its original
// source occurrence; weak keys retain only the private self-bound cell.
type Cell struct{self *Cell;value any}
var none=func()*Cell{c:=&Cell{};c.self=c;return c}()
type Option[V any] struct{cell *Cell}
type RepresentationUnavailable struct{}
func(*RepresentationUnavailable)Error()string{return "unresolved source AST Option representation"}
func(o Option[V])Cell()*Cell{
    if !o.Known(){panic(&RepresentationUnavailable{})}
    return o.cell
}
func None[V any]()Option[V]{return Option[V]{cell:none}}
func Some[V any](value V)Option[V]{
    var erased any=value
    if r:=reflect.ValueOf(erased);r.IsValid()&&r.Kind()==reflect.Pointer&&r.IsNil(){erased=nil}
    c:=&Cell{value:erased};c.self=c
    return Option[V]{cell:c}
}
func(o Option[V])Known()bool{return o.cell!=nil&&o.cell.self==o.cell}
func(o Option[V])IsEmpty()bool{return o.Cell()==none}
func(o Option[V])IsDefined()bool{return !o.IsEmpty()}
func(o Option[V])Get()V{
    cell:=o.Cell()
    if cell==none{panic(rt.NewNoSuchElementException("None.get"))}
    if cell.value==nil{
        kind:=reflect.TypeFor[V]().Kind()
        if kind==reflect.Pointer||kind==reflect.Interface{var zero V;return zero}
        panic(&RepresentationUnavailable{})
    }
    if value,ok:=cell.value.(V);ok{return value}
    panic(&RepresentationUnavailable{})
}
// Actual same source reference across covariant typed views, not
// structural equality or a newly allocated Some/None.
func Same[A,B any](a Option[A],b Option[B])bool{return a.Cell()==b.Cell()}
func CovariantView[A,B any](o Option[A])(Option[B],bool){
    a,b:=reflect.TypeFor[A](),reflect.TypeFor[B]()
    if !o.Known()||(a!=b&&(b.Kind()!=reflect.Interface||!a.Implements(b))){return Option[B]{},false}
    return Option[B]{cell:o.Cell()},true
}
func(o Option[V])ProductChildren()[]any{
    cell:=o.Cell()
    if cell==none{return nil}
    return []any{cell.value}
}

// Actual erased Scala Option across a ClassTag-guarded narrower
// reference view (selected PIdnRef[PTypedVarDecl]). Same source cell,
// not a second Some allocation or arbitrary Go underlying conversion.
func NarrowView[A,B any](o Option[A])(Option[B],bool){
    a,b:=reflect.TypeFor[A](),reflect.TypeFor[B]()
    if !o.Known()||(a!=b&&(a.Kind()!=reflect.Interface||!b.Implements(a))){return Option[B]{},false}
    if o.IsDefined(){
        value:=o.Cell().value
        if value==nil{return Option[B]{},false}
        if _,ok:=value.(B);!ok{return Option[B]{},false}
    }
    return Option[B]{cell:o.Cell()},true
}
