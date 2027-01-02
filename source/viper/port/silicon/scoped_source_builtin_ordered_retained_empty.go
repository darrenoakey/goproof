// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Technical typed view of an already retained original
// InsertionOrderedSet.empty singleton, without another module demand.
package silicon

func sourceBuiltinOrderedRetainedEmpty[A any](token any,w *sourceBuiltinOrderedWitness[A],known func(any)bool)(*sourceBuiltinOrderedSet[A],bool){
 if token==nil||!w.known()||known==nil||!known(token){return nil,false}
 if w.setOwner!=nil{
  s:=w.setOwner
  same,k:=w.same(s.canonical,token)
  return s,k&&same&&s.known()&&s.elements.size==0
 }
 // Read the actual retained backing via the original owner's witness;
 // do not invoke VectorMap.empty or InsertionOrderedSet.empty again.
 actual,k:=w.emptySetElements(token);if !k||actual==nil{return nil,false}
 m,k:=w.mapView(actual);if !k||m.size!=0{return nil,false}
 s:=&sourceBuiltinOrderedSet[A]{elements:m,canonical:token}
 s.self=s;w.setOwner=s
 return s,s.known()
}
