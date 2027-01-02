// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original actual InsertionOrderedSet and fitting VectorMap
// generic source family. Physical erased empty authorities required.
package silicon
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewritervec")
type sourceBuiltinVectorMapValue struct{slot int;unit struct{}}
type sourceBuiltinVectorMap[A any] struct{
    self *sourceBuiltinVectorMap[A]
    fields sourcewritervec.SourceWriterEffectVector[any]
    authority *sourceBuiltinOrderedWitness[A]
    underlying scalachamp.Map[A,*sourceBuiltinVectorMapValue]
    size,dropped int
    keyKnown func(A)bool
}
func(m *sourceBuiltinVectorMap[A])known()bool{return m!=nil&&m.self==m&&m.keyKnown!=nil&&m.authority.known()&&m.fields.Known()&&m.underlying.Valid()&&m.underlying.Factory()==scalachamp.HashMapFactory&&m.dropped==0&&m.size==m.underlying.Len()&&m.size<=m.fields.Len()&&m.fields.Len()<=32&&(m.size!=0||m.fields.Len()==0)}
func sourceBuiltinVectorMapNew[A any](fields sourcewritervec.SourceWriterEffectVector[any],underlying scalachamp.Map[A,*sourceBuiltinVectorMapValue],w *sourceBuiltinOrderedWitness[A])(*sourceBuiltinVectorMap[A],bool){
    if !w.known(){return nil,false};m:=&sourceBuiltinVectorMap[A]{fields:fields,underlying:underlying,size:underlying.Len(),keyKnown:w.keyKnown,authority:w};m.self=m;return m,m.known()
}
func(m *sourceBuiltinVectorMap[A])updated(key A)(*sourceBuiltinVectorMap[A],bool){
    if !m.known()||!m.keyKnown(key){return nil,false}
    // Original independent underlying.get and Some/None after
    // original preceding contains, retained slot for existing key.
    value,found,k:=m.underlying.Get(key);if !k{return nil,false}
    opt:=sourceoption.None[*sourceBuiltinVectorMapValue]();if found{if value==nil{return nil,false};opt=sourceoption.Some(value)}
    if opt.IsDefined(){
        old:=opt.Get();entry:=&sourceBuiltinVectorMapValue{slot:old.slot}
        u,k:=m.underlying.Updated(key,entry);if !k{return nil,false}
        return sourceBuiltinVectorMapNew(m.fields,u,m.authority)
    }
    fields,k:=sourcewritervec.AppendOne[any](m.fields,key);if !k{return nil,false}
    entry:=&sourceBuiltinVectorMapValue{slot:m.fields.Len()+m.dropped}
    u,k:=m.underlying.Updated(key,entry);if !k{return nil,false}
    return sourceBuiltinVectorMapNew(fields,u,m.authority)
}
type sourceBuiltinOrderedSet[A any]struct{self *sourceBuiltinOrderedSet[A];elements *sourceBuiltinVectorMap[A];canonical any;freshEmpty bool}
func(s *sourceBuiltinOrderedSet[A])known()bool{return s!=nil&&s.self==s&&s.elements.known()&&((s.elements.size==0&&s.elements.authority.mapOwner==s.elements&&((s.canonical!=nil)!=s.freshEmpty))||(s.elements.size>0&&s.canonical==nil&&!s.freshEmpty))}
type sourceBuiltinOrderedWitness[A any]struct{
    self *sourceBuiltinOrderedWitness[A]
    module func()bool
    vectorMapEmpty,emptySet func()(any,bool)
    emptySetElements func(any)(any,bool)
    same func(any,any)(bool,bool)
    keys *scalachamp.Ops[A]
    keyKnown func(A)bool
    mapOwner *sourceBuiltinVectorMap[A]
    mapIdentity any
    setOwner *sourceBuiltinOrderedSet[A]
}
func(w *sourceBuiltinOrderedWitness[A])known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.vectorMapEmpty!=nil&&w.emptySet!=nil&&w.emptySetElements!=nil&&w.same!=nil&&w.keys!=nil&&w.keyKnown!=nil}
func(w *sourceBuiltinOrderedWitness[A])mapEmpty()(*sourceBuiltinVectorMap[A],bool){
    if !w.known(){return nil,false}
    actual,k:=w.vectorMapEmpty();if !k||actual==nil{return nil,false}
    return w.mapView(actual)
}
func(w *sourceBuiltinOrderedWitness[A])mapView(actual any)(*sourceBuiltinVectorMap[A],bool){
    if !w.known()||actual==nil{return nil,false}
    if w.mapOwner!=nil{same,k:=w.same(w.mapIdentity,actual);return w.mapOwner,k&&same&&w.mapOwner.known()&&w.mapOwner.size==0}
    ops,k:=scalachamp.NewMapOps(w.keys,func(a,b *sourceBuiltinVectorMapValue)(bool,bool){return a==b,a!=nil&&b!=nil});if !k{return nil,false}
    u,k:=scalachamp.EmptyMap(ops,scalachamp.HashMapFactory);if !k{return nil,false}
    m,k:=sourceBuiltinVectorMapNew(sourcewritervec.EmptySourceVector[any](),u,w);if !k{return nil,false}
    w.mapOwner,w.mapIdentity=m,actual;return m,true
}
type sourceBuiltinOrderedBuilder[A any]struct{w *sourceBuiltinOrderedWitness[A];elements *sourceBuiltinVectorMap[A]}
func sourceBuiltinOrderedNewBuilder[A any](w *sourceBuiltinOrderedWitness[A])(*sourceBuiltinOrderedBuilder[A],bool){
    m,k:=w.mapEmpty();if !k{return nil,false};return &sourceBuiltinOrderedBuilder[A]{w,m},true
}
func(b *sourceBuiltinOrderedBuilder[A])add(key A)bool{
    if b==nil||!b.elements.known()||!b.elements.keyKnown(key){return false}
    present,k:=b.elements.underlying.Contains(key);if !k{return false};if present{return true}
    next,k:=b.elements.updated(key);if !k{return false};b.elements=next;return true
}
func(b *sourceBuiltinOrderedBuilder[A])result()(*sourceBuiltinOrderedSet[A],bool){
    if b==nil||!b.elements.known()||!b.w.known(){return nil,false}
    if b.elements.size==0{
        token,k:=b.w.emptySet();if !k||token==nil{return nil,false}
        if b.w.setOwner!=nil{same,k:=b.w.same(b.w.setOwner.canonical,token);return b.w.setOwner,k&&same&&b.w.setOwner.known()}
        // Actual canonical emptySet has its own retained VectorMap
        // backing. Witness field read is technical, not a second
        // VectorMap.empty method occurrence.
        actual,k:=b.w.emptySetElements(token);if !k||actual==nil{return nil,false}
        m,k:=b.w.mapView(actual);if !k||m!=b.elements{return nil,false}
        s:=&sourceBuiltinOrderedSet[A]{elements:m,canonical:token};s.self=s;b.w.setOwner=s;return s,true
    }
    s:=&sourceBuiltinOrderedSet[A]{elements:b.elements};s.self=s;return s,true
}
func(s *sourceBuiltinOrderedSet[A])incl(key A)(*sourceBuiltinOrderedSet[A],bool){
    if !s.known()||!s.elements.keyKnown(key){return nil,false}
    present,k:=s.elements.underlying.Contains(key);if !k{return nil,false};if present{return s,true}
    m,k:=s.elements.updated(key);if !k{return nil,false};r:=&sourceBuiltinOrderedSet[A]{elements:m};r.self=r;return r,true
}
type sourceBuiltinVectorMapField[A any]struct{slot int;key A}
type sourceBuiltinVectorMapTuple[A any]struct{key A;unit struct{}}
type sourceBuiltinOrderedIterator[A any]struct{m *sourceBuiltinVectorMap[A];length,slot int;key A}
func(i *sourceBuiltinOrderedIterator[A])advance()bool{
    next:=i.slot+1
    if next>=i.length{var no A;i.slot=i.length;i.key=no;return true}
    entry,k:=i.m.nextValidField(next);if !k{return false}
    if entry.slot==-1{var no A;i.slot=i.length;i.key=no;return true}
    i.slot,i.key=entry.slot,entry.key;return true
}
func(s *sourceBuiltinOrderedSet[A])iterator()(*sourceBuiltinOrderedIterator[A],bool){
    if !s.known(){return nil,false}
    i:=&sourceBuiltinOrderedIterator[A]{m:s.elements,length:s.elements.fields.Len(),slot:-1};if !i.advance(){return nil,false};return i,true
}
func(i *sourceBuiltinOrderedIterator[A])hasNext()(bool,bool){if i==nil||!i.m.known(){return false,false};return i.slot<i.length,true}
func(i *sourceBuiltinOrderedIterator[A])next()(A,bool){
    var no A;more,k:=i.hasNext();if !k||!more{return no,false}
    value,k:=i.m.underlying.ApplyQualified(i.key);if !k||value==nil{return no,false}
    pair:=&sourceBuiltinVectorMapTuple[A]{key:i.key,unit:value.unit}
    if !i.advance(){return no,false};return pair.key,true
}


// Original direct InsertionOrderedSet.empty (also apply() body).
// Exact module access followed by actual emptySet getter; view
// authority must come from that singleton's retained elements, not
// an extra independent VectorMap.empty source method call.
func sourceBuiltinOrderedEmpty[A any](w *sourceBuiltinOrderedWitness[A])(*sourceBuiltinOrderedSet[A],bool){
    if !w.known()||!w.module(){return nil,false}
    token,k:=w.emptySet();if !k||token==nil{return nil,false}
    if w.setOwner!=nil{same,k:=w.same(w.setOwner.canonical,token);return w.setOwner,k&&same&&w.setOwner.known()}
    actual,k:=w.emptySetElements(token);if !k||actual==nil{return nil,false}
    m,k:=w.mapView(actual);if !k{return nil,false}
    s:=&sourceBuiltinOrderedSet[A]{elements:m,canonical:token};s.self=s;w.setOwner=s;return s,true
}
