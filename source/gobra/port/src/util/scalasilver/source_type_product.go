// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned Silver Type.scala56–205 and AdtASTExtension.scala111–112.
// Closed actual source Silver Type first-list product law for Gobra
// TerminationDomainTransformer.scala50–56 distinct prerequisite; shared
// without semantic changes for other actual source Silver product owners.
// Not general Silver Node equality or ExtensionType fallback.
package scalasilver

import (
    "gobra-direct/viper/rt"
    vpr "gobra-direct/viper/silver"
)

// Preserve the original Gobra-side projected field ABI, with one actual
// owner-neutral Silver source law rather than a duplicate implementation.
type sourceMeasureTypeFields struct{
    tag string
    name string
    children []vpr.Type
    typeBindings rt.Map[*vpr.TypeVar,vpr.Type]
    stringBindings rt.Map[string,string]
}
func sourceMeasureTypeTag(t vpr.Type)(string,bool){return vpr.SourceMeasureTypeTag(t)}
func sourceMeasureTypeFieldsOf(t vpr.Type)(sourceMeasureTypeFields,bool){
    f,known:=vpr.SourceMeasureTypeFieldsOf(t)
    return sourceMeasureTypeFields{f.Tag,f.Name,f.Children,f.TypeBindings,f.StringBindings},known
}
func SourceTypeEqual(a,b vpr.Type)(bool,bool){return vpr.SourceTypeEqual(a,b)}
func SourceTypeHash(a vpr.Type)(uint32,bool){return vpr.SourceTypeHash(a)}
func SourceTypeSame(a,b vpr.Type)(bool,bool){return vpr.SourceTypeSame(a,b)}
