// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Resolver.scala994–1079 actual selected target=None and initially
// null scope NameAnalyser collector partial functions.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
type sourceNameCheckState struct{
    analyser *NameAnalyser
    owner *sourceNameAnalyserOwner
    target sourceoption.Option[PNode]
    curScope PScope
    scopeStack *sourceNameScopeStack
    opaque int32
}
func sourceNewNameCheckState(x *NameAnalyser,target sourceoption.Option[PNode],initial PScope)(*sourceNameCheckState,bool){
    o,k:=sourceNameAnalyserFields(x)
    if !k||!target.Known()||!target.IsEmpty()||initial!=nil{return nil,false}
    // Actual local curScope initial null, getMap closure then
    // source mutable.Stack(), opaque counter zero.
    return &sourceNameCheckState{analyser:x,owner:o,target:target,curScope:initial,scopeStack:sourceNewNameScopeStack()},true
}
func(s *sourceNameCheckState)localOption(id PScope_Id)(sourceoption.Option[*sourceDeclarationMap],bool){
    no:=sourceoption.None[*sourceDeclarationMap]()
    v,found,k:=s.owner.local.Get(id);if !k{return no,false}
    if !found{return no,true}
    if !v.known(){return no,false}
    return sourceoption.Some(v),true
}
func(s *sourceNameCheckState)getMap()(*sourceDeclarationMap,bool){
    // Actual Option(curScope).map(_.scopeId).map(local.get(_).get)
    // before independent lazy global default.
    scope:=sourceoption.None[PScope]()
    if s.curScope!=nil{
        if !sourcePNodeOwned(s.curScope){return nil,false}
        scope=sourceoption.Some(s.curScope)
    }
    scopeID:=sourceoption.None[PScope_Id]()
    if !scope.IsEmpty(){scopeID=sourceoption.Some(scope.Get().ScopeId())}
    m:=sourceoption.None[*sourceDeclarationMap]()
    if !scopeID.IsEmpty(){
        response,k:=s.localOption(scopeID.Get());if !k{return nil,false}
        m=sourceoption.Some(response.Get())
    }
    if m.IsEmpty(){return s.owner.global,true}
    return m.Get(),true
}
func sourceNameDiagnosticPosition(p Position)(string,bool){
    // Selected actual parsed FilePosition.toString lazy. Existing
    // native Path representation / SourcePosition lift held.
    x,ok:=p.(*FilePosition)
    if !ok||x==nil||x.file==nil{return "",false}
    return x.String(),true
}
func sourceNameRecordDuplicate(x *NameAnalyser,d PDeclaration,other func()PDeclaration)bool{
    o,k:=sourceNameAnalyserFields(x);if !k||!sourcePNodeOwned(d)||other==nil{return false}
    // Original messages ++= captures left before constructing
    // FastMessaging.message value and eager interpolated label.
    old:=o.messages
    errorNode:=d.Idndef();if !sourcePNodeOwned(errorNode){return false}
    name:=d.Idndef().Name()
    left,k:=sourceNameDiagnosticPosition(d.Idndef().Pos().F1);if !k{return false}
    od:=other();if !sourcePNodeOwned(od){return false}
    right,k:=sourceNameDiagnosticPosition(od.Idndef().Pos().F1);if !k{return false}
    label:="duplicate identifier `"+name+"` at "+left+" and at "+right
    // Original FastMessaging.message cond/error default true;
    // errorPosition after independently complete label, then actual
    // singleton IndexedSeq Vector and List non-list concat.
    actualPos,known:=sourcePNodeErrorPosition(errorNode);if !known{return false}
    pos,ok:=actualPos.(*SourcePosition);if !ok||pos==nil{return false}
    msg:=NewFastMessage(label,pos,true)
    v,k:=sourcewritervec.BuildFrom(sourcewritervec.EmptySourceVector[*FastMessage](),[]*FastMessage{msg});if !k{return false}
    o.messages=sourcewriterlist.AppendVector(old,v)
    x.messages=o.messages.Values()
    return true
}
func(s *sourceNameCheckState)downDefined(n PNode)bool{
    switch n.(type){
    case PDeclaration,PScope,PIdnUseName,PNameAnalyserOpaque:return true
    default:return s.target.IsDefined()
    }
}
func(s *sourceNameCheckState)down(n PNode)bool{
    if !sourcePNodeOwned(n){return false}
    // Selected target=None => target.orNull is null, which cannot
    // equal a valid source PNode. Actual target Some scope lookup held.
    if _,opaque:=n.(PNameAnalyserOpaque);opaque{
        s.opaque++
    }else if s.opaque>0{
    }else if d,ok:=n.(PDeclaration);ok{
        local,k:=s.getMap();if !k||!local.newDecl(d){return false}
        clash,k:=local.checkUnique(d,true);if !k{return false}
        if !clash.IsEmpty()&&!sourceNameRecordDuplicate(s.analyser,d,func()PDeclaration{return clash.Get()}){return false}
    }else if ref,ok:=n.(PIdnUseName);ok&&s.target.IsEmpty(){
        local,k:=s.getMap();if !k||!local.newRef(ref){return false}
    }
    // Independent second match after declaration/reference callback.
    if s.opaque>0{return true}
    if scope,ok:=n.(PScope);ok{
        id:=scope.ScopeId()
        _,member:=scope.(PMember)
        next,k:=sourceNewDeclarationMap(member,false);if !k{return false}
        // Actual HashMap.put fresh old Option (even discarded).
        if _,k=s.owner.local.Put(id,next);!k{return false}
        if !s.scopeStack.push(s.curScope){return false}
        s.curScope=scope
    }
    return true
}
func(s *sourceNameCheckState)upDefined(n PNode)bool{
    switch n.(type){case PScope,PNameAnalyserOpaque:return true;default:return false}
}
func(s *sourceNameCheckState)up(n PNode)bool{
    if !sourcePNodeOwned(n){return false}
    if _,opaque:=n.(PNameAnalyserOpaque);opaque{
        s.opaque--;return true
    }
    if s.opaque>0{return true}
    if _,scope:=n.(PScope);!scope{return true}
    if s.curScope==nil||!sourcePNodeOwned(s.curScope){return false}
    pop,k:=s.localOption(s.curScope.ScopeId());if !k{return false}
    popMap:=pop.Get()
    next,k:=s.scopeStack.pop();if !k{return false}
    s.curScope=next
    outer,k:=s.getMap();if !k{return false}
    clashes,k:=outer.merge(popMap);if !k{return false}
    return sourcewriterlist.Forall(clashes,func(c *sourceDeclarationClash)bool{
        if c==nil{return false}
        return sourceNameRecordDuplicate(s.analyser,c.inner,func()PDeclaration{return c.outer})
    })
}
