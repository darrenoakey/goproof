// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original InsertionOrderedSet.excl and Scala 2.13.18 VectorMap.removed
// /nextValidField, selected fitting Vector1, no tail/init (dropped=0).
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/sourcewritervec")
// Actual original Tombstone private primary distance; fresh reference
// per occurrence, not a deleted key or independently compacted Vector.
type sourceBuiltinVectorMapTombstone struct{distance int}
func(m *sourceBuiltinVectorMap[A])nextValidField(slot int)(*sourceBuiltinVectorMapField[A],bool){
 if !m.known()||slot<0{return nil,false}
 for slot<m.fields.Len(){
  value:=m.fields.At(slot)
  if tomb,k:=value.(*sourceBuiltinVectorMapTombstone);k{
   if tomb==nil||tomb.distance<=0{return nil,false};slot+=tomb.distance;continue
  }
  key,k:=value.(A);if !k||!m.keyKnown(key){return nil,false}
  return &sourceBuiltinVectorMapField[A]{slot:slot,key:key},true
 }
 return &sourceBuiltinVectorMapField[A]{slot:-1},true
}
func(m *sourceBuiltinVectorMap[A])removed(key A)(*sourceBuiltinVectorMap[A],bool){
 if !m.known()||!m.keyKnown(key){return nil,false}
 // Original VectorMap.removed empty uses same actual map factory.
 if m.size==0{return m.authority.mapEmpty()}
 fs:=m.fields;sz:=fs.Len()
 value,found,k:=m.underlying.Get(key);if !k{return nil,false}
 opt:=sourceoption.None[*sourceBuiltinVectorMapValue]();if found{if value==nil{return nil,false};opt=sourceoption.Some(value)}
 if opt.IsEmpty(){return m,true}
 if m.size==1{return m.authority.mapEmpty()}
 // Original Some(slot,_) and separate next-of-kin computation before
 // first fresh Tombstone/update. Subsequent accesses use new fs.
 slot:=opt.Get().slot-m.dropped
 if slot<0||slot>=sz{return nil,false}
 next:=slot+1
 if slot<sz-1{if tomb,k:=fs.At(slot+1).(*sourceBuiltinVectorMapTombstone);k{if tomb==nil||tomb.distance<=0{return nil,false};next=slot+tomb.distance+1}}
 if next>sz{return nil,false}
 fs,k=sourcewritervec.UpdatedOneFitting[any](fs,slot,&sourceBuiltinVectorMapTombstone{distance:next-slot});if !k{return nil,false}
 first:=slot
 if slot>0{
  if tomb,k:=fs.At(slot-1).(*sourceBuiltinVectorMapTombstone);k{
   if tomb==nil{return nil,false}
   d:=tomb.distance
   if d<0{first=slot+d;if first<0{first=0}}else if d==1{first=slot-1}else{return nil,false}
  }
 }
 fs,k=sourcewritervec.UpdatedOneFitting[any](fs,first,&sourceBuiltinVectorMapTombstone{distance:next-first});if !k{return nil,false}
 last:=next-1
 if last!=first{fs,k=sourcewritervec.UpdatedOneFitting[any](fs,last,&sourceBuiltinVectorMapTombstone{distance:first-1-last});if !k{return nil,false}}
 // Original underlying - key only after all three original updates.
 u,k:=m.underlying.RemovedQualified(key);if !k{return nil,false}
 return sourceBuiltinVectorMapNew(fs,u,m.authority)
}
func(s *sourceBuiltinOrderedSet[A])excl(key A)(*sourceBuiltinOrderedSet[A],bool){
 if !s.known()||!s.elements.keyKnown(key){return nil,false}
 present,k:=s.elements.underlying.Contains(key);if !k{return nil,false};if !present{return s,true}
 m,k:=s.elements.removed(key);if !k{return nil,false}
 // Original new InsertionOrderedSet even when VectorMap.removed
 // returned canonical VectorMap.empty. Not canonical emptySet.
 out:=&sourceBuiltinOrderedSet[A]{elements:m,freshEmpty:m.size==0};out.self=out
 return out,out.known()
}
func sourceBuiltinOrderedRemovedAll[A any](left,right *sourceBuiltinOrderedSet[A])(*sourceBuiltinOrderedSet[A],bool){
 if !left.known()||!right.known(){return nil,false}
 // Original immutable.SetOps.removedAll = that.iterator.foldLeft(coll)(_ - _)
 it,k:=right.iterator();if !k{return nil,false};result:=left
 for{more,k:=it.hasNext();if !k{return nil,false};if !more{return result,true};key,k:=it.next();if !k{return nil,false};result,k=result.excl(key);if !k{return nil,false}}
}
