// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original DefaultSetsContributor actual SetType companion and
// map extractor/field type getter, no raw projection reconstruction.
package silver
func ScopedSourceBuiltinSetType(t Type)(*SetType,bool){
    actual,k:=sourceNewSilverCollectionType("SetType",t);if !k{return nil,false}
    s,k:=actual.(*SetType);return s,k&&sourceSilverCollectionKnown(s)
}
func ScopedSourceBuiltinMapTypeElements(t Type)(Type,Type,bool){
    x,k:=t.(*MapType);if !k||!sourceSilverCollectionKnown(x){return nil,nil,false}
    // Original case class MapType extractor retained first-list
    // key then value (both used by positive callback).
    return x.KeyType(),x.ValueType(),true
}
func ScopedSourceBuiltinFieldType(f *Field)(Type,bool){
    if !sourcePureFunctionNodeOwned(f){return nil,false}
    t:=f.Typ();return t,sourcePureFunctionNodeOwned(t)
}
