// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Selected actual InsertionOrderedSet[Field] and VectorMap append-only paths.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewritervec")
type sourceFieldVectorMapValue struct{slot int;unit struct{}}
type sourceFieldVectorMap struct{
 self *sourceFieldVectorMap
 fields sourcewritervec.SourceWriterEffectVector[*silver.Field]
 underlying scalachamp.Map[*silver.Field,*sourceFieldVectorMapValue]
 size,dropped int
}
func sourceFieldVectorMapKnown(m *sourceFieldVectorMap)bool{return m!=nil&&m.self==m&&m.fields.Known()&&m.underlying.Valid()&&m.underlying.Factory()==scalachamp.HashMapFactory&&m.dropped==0&&m.size==m.underlying.Len()&&m.size==m.fields.Len()}
func sourceNewFieldVectorMap(fields sourcewritervec.SourceWriterEffectVector[*silver.Field],underlying scalachamp.Map[*silver.Field,*sourceFieldVectorMapValue])(*sourceFieldVectorMap,bool){
 m:=&sourceFieldVectorMap{fields:fields,underlying:underlying,size:underlying.Len()};m.self=m;return m,sourceFieldVectorMapKnown(m)
}
func(m *sourceFieldVectorMap)updated(key *silver.Field)(*sourceFieldVectorMap,bool){
 if !sourceFieldVectorMapKnown(m)||!silver.ScopedSourceSiliconQuantifiedFieldKnown(key){return nil,false}
 // Original underlying.get then actual Some/None, distinct from preceding contains.
 value,found,k:=m.underlying.Get(key);if !k{return nil,false};opt:=sourceoption.None[*sourceFieldVectorMapValue]();if found{if value==nil{return nil,false};opt=sourceoption.Some(value)}
 if opt.IsDefined(){v:=opt.Get();entry:=&sourceFieldVectorMapValue{slot:v.slot};u,k:=m.underlying.Updated(key,entry);if !k{return nil,false};return sourceNewFieldVectorMap(m.fields,u)}
 fields,k:=sourcewritervec.AppendOne(m.fields,key);if !k{return nil,false}
 entry:=&sourceFieldVectorMapValue{slot:m.fields.Len()+m.dropped};underlying,k:=m.underlying.Updated(key,entry);if !k{return nil,false};return sourceNewFieldVectorMap(fields,underlying)
}

// Actual erased canonical VectorMap and InsertionOrderedSet empty
// authority comes from the owner witness. No unrelated typed singleton
// identity claim based solely on its zero length.
type sourceInsertionOrderedFieldSet struct{self *sourceInsertionOrderedFieldSet;elements *sourceFieldVectorMap;canonical any}
type sourceInsertionOrderedFieldWitness struct{
    self *sourceInsertionOrderedFieldWitness
    module func()bool
    vectorMapEmpty func()(any,bool)
    emptySet func()(any,bool)
    same func(any,any)(bool,bool)
    mapOwner *sourceFieldVectorMap
    mapIdentity any
    setOwner *sourceInsertionOrderedFieldSet
}
func(w *sourceInsertionOrderedFieldWitness)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.vectorMapEmpty!=nil&&w.emptySet!=nil&&w.same!=nil}
func sourceInsertionOrderedFieldSetKnown(x *sourceInsertionOrderedFieldSet)bool{return x!=nil&&x.self==x&&sourceFieldVectorMapKnown(x.elements)&&(x.elements.size==0)==(x.canonical!=nil)}
func sourceInsertionOrderedFieldModule(w *sourceInsertionOrderedFieldWitness)bool{return w.known()&&w.module()}
func sourceInsertionOrderedFieldMapEmpty(w *sourceInsertionOrderedFieldWitness)(*sourceFieldVectorMap,bool){
    if !w.known(){return nil,false}
    actual,k:=w.vectorMapEmpty();if !k||actual==nil{return nil,false}
    if w.mapOwner!=nil{same,k:=w.same(w.mapIdentity,actual);return w.mapOwner,k&&same&&sourceFieldVectorMapKnown(w.mapOwner)&&w.mapOwner.size==0}
    keys,k:=scalachamp.NewOps(silver.ScopedSourceSiliconQuantifiedFieldHash,silver.ScopedSourceSiliconQuantifiedFieldEqual,func(a,b *silver.Field)(bool,bool){return a==b,silver.ScopedSourceSiliconQuantifiedFieldKnown(a)&&silver.ScopedSourceSiliconQuantifiedFieldKnown(b)});if !k{return nil,false}
    ops,k:=scalachamp.NewMapOps(keys,func(a,b *sourceFieldVectorMapValue)(bool,bool){return a==b,a!=nil&&b!=nil});if !k{return nil,false}
    underlying,k:=scalachamp.EmptyMap(ops,scalachamp.HashMapFactory);if !k{return nil,false}
    m,k:=sourceNewFieldVectorMap(sourcewritervec.EmptySourceVector[*silver.Field](),underlying);if !k{return nil,false}
    w.mapOwner,w.mapIdentity=m,actual;return m,true
}
type sourceInsertionOrderedFieldBuilder struct{elements *sourceFieldVectorMap}
func(b *sourceInsertionOrderedFieldBuilder)addOne(elem *silver.Field)bool{
    if b==nil||!sourceFieldVectorMapKnown(b.elements)||!silver.ScopedSourceSiliconQuantifiedFieldKnown(elem){return false}
    present,k:=b.elements.underlying.Contains(elem);if !k{return false};if present{return true}
    next,k:=b.elements.updated(elem);if !k{return false};b.elements=next;return true
}
func sourceInsertionOrderedFieldFrom(src *silver.ScopedSourceQuantifiedFieldSet,w *sourceInsertionOrderedFieldWitness)(*sourceInsertionOrderedFieldSet,bool){
    if !silver.ScopedSourceQuantifiedFieldSetKnown(src)||!w.known(){return nil,false}
    // Actual apply(Iterable) -> from, non-InsertionOrderedSet ->
    // newBuilder with independent VectorMap.empty before source iterator.
    m,k:=sourceInsertionOrderedFieldMapEmpty(w);if !k{return nil,false};b:=&sourceInsertionOrderedFieldBuilder{m}
    it,k:=silver.ScopedSourceQuantifiedFieldsIterator(src);if !k{return nil,false}
    for{more,k:=it.HasNext();if !k{return nil,false};if !more{break};field,k:=it.Next();if !k||!b.addOne(field){return nil,false}}
    if b.elements.size==0{
        token,k:=w.emptySet();if !k||token==nil{return nil,false}
        if w.setOwner!=nil{same,k:=w.same(w.setOwner.canonical,token);return w.setOwner,k&&same&&sourceInsertionOrderedFieldSetKnown(w.setOwner)}
        x:=&sourceInsertionOrderedFieldSet{elements:b.elements,canonical:token};x.self=x;w.setOwner=x;return x,true
    }
    x:=&sourceInsertionOrderedFieldSet{elements:b.elements};x.self=x;return x,true
}
