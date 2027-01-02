// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source-law prerequisite: Scala 2.13.18 Vector.scala (36–64, 345–360,
// 1891–1977), Gobra Ast.scala (105, 110–124), ParseTreeTranslator.scala
// (2453–2496, 2511, 2624–2628), Parser.scala (439–445), and Kiama
// Comparison.scala (26–44), RewriterCore.scala (676–695).
// Only the actual import-precondition Vector's visited/builder result
// and immutable ordered element projection are represented here.
// This is not a general persistent Vector implementation or an active
// AST field migration.
package frontend

// sourceAstVectorCell is the source Vector object's retained identity.
// The immutable contents are owned by this actual nonzero allocation,
// not a second authoritative slice or an identity derived from content.
// The empty object is shared with any future admitted covariant view.
type sourceAstVectorCell struct {
    elements []any
}

var sourceAstVector0 = &sourceAstVectorCell{}

// The actual shared Scala Vector0 reference for the independently typed
// internal StructT.field Vector view. No contents or mutation are exposed;
// this is the existing canonical cell, not a separate empty identity.
func SourceCanonicalVector0Reference() any {return sourceAstVector0}
// Exact actual singleton witness for lower source Writer owners.
func(c *sourceAstVectorCell)IsSourceCanonicalVector0()bool{return c==sourceAstVector0}


// SourceImportPresVector is a typed view of the retained actual Vector
// containing PExpression import preconditions. A copied view is not a
// new source Vector. The zero Go view is not source Vector0.
type SourceImportPresVector struct {
    cell *sourceAstVectorCell
}

type sourceImportPresVectorRepresentationUnavailable struct{}
func (*sourceImportPresVectorRepresentationUnavailable) Error() string {
    return "unresolved import-precondition source Vector representation"
}

func (v SourceImportPresVector) sourceCell() *sourceAstVectorCell {
    if v.cell==nil { panic(&sourceImportPresVectorRepresentationUnavailable{}) }
    return v.cell
}

// Actual Vector.from on the mapped non-Vector parser view and actual
// VectorBuilder.result return Vector0 for empty and allocate a fresh
// Vector for nonempty. No general Vector.from(existing Vector) call is
// represented by this constructor. Retain the ordered already-visited
// or built values independently of the caller's native slice.
func newSourceImportPresVectorResult(values []PExpression) SourceImportPresVector {
    if len(values)==0 { return SourceImportPresVector{cell:sourceAstVector0} }
    if int64(len(values))>int64(1<<31-1) {
        panic(&sourceImportPresVectorRepresentationUnavailable{})
    }
    elements:=make([]any,len(values))
    for i,value:=range values { elements[i]=value }
    return SourceImportPresVector{cell:&sourceAstVectorCell{elements:elements}}
}

func NewSourceImportPresVectorFromVisited(values []PExpression) SourceImportPresVector {
    return newSourceImportPresVectorResult(values)
}

func NewSourceImportPresVectorFromBuilderResult(values []PExpression) SourceImportPresVector {
    return newSourceImportPresVectorResult(values)
}

func (v SourceImportPresVector) Len() int { return len(v.sourceCell().elements) }

// Values is only an ordered native projection; no new source Vector is
// allocated and callers cannot replace the retained source elements.
func (v SourceImportPresVector) Values() []PExpression {
    elements:=v.sourceCell().elements
    if len(elements)==0 { return nil }
    values:=make([]PExpression,len(elements))
    for i,element:=range elements {
        if element==nil { continue }
        value,ok:=element.(PExpression)
        if !ok { panic(&sourceImportPresVectorRepresentationUnavailable{}) }
        values[i]=value
    }
    return values
}

// Kiama same compares Vector references, not contents. This is not
// Scala collection equality and says nothing about legacy native slices.
func SameRetainedSourceImportPresVectors(a,b any) (same,handled bool) {
    left,lok:=a.(SourceImportPresVector)
    right,rok:=b.(SourceImportPresVector)
    if !lok || !rok { return false,false }
    return left.sourceCell()==right.sourceCell(),true
}

// The source iterable's ordered elements, not Product fields and not a
// reconstructed Vector. The caller traverses this native copy.
func SourceImportPresVectorElements(v any) ([]PExpression,bool) {
    vector,ok:=v.(SourceImportPresVector)
    if !ok { return nil,false }
    return vector.Values(),true
}
