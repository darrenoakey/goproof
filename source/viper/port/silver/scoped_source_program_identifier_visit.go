// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Program.scala219–274 actual checkNamesInScope, Visitor82–88
// original visitOpt current first and no descent on nested scope.
package silver
import(
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourcewriterlist"
)
func sourceProgramCheckNames(sc Scope,outer sourceProgramDeclarationMap,ops *scalachamp.MapOps[string,Declaration],scopeActive map[Node]bool)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 root,ok:=sc.(Node);if !ok||!sourcePureFunctionNodeOwned(root)||scopeActive[root]{return no,false}
 scopeActive[root]=true;defer delete(scopeActive,root)
 declarations,errors,known:=sourceProgramScopeDeclare(sc,outer,ops);if !known{return no,false}
 active:=make(map[Node]bool)
 var visit func(Node)bool
 visit=func(n Node)bool{
    if !sourcePureFunctionNodeOwned(n)||active[n]{return false}
    active[n]=true;defer delete(active,n)
    if nested,ok:=n.(Scope);ok{
        // Original stable structural comparison sc == currentScope,
        // not Go pointer-only bypass on distinct equal scopes.
        same,known:=sourceProgramScopeNodeEqual(n,root,make(map[sourceParsedNodePair]bool));if !known{return false}
        if !same{
            nextMap:=declarations
            // DomainFunc starts an independent actual empty HashMap.
            if _,reset:=n.(*DomainFunc);reset{
                nextMap,known=scalachamp.EmptyMap(ops,scalachamp.HashMapFactory);if !known{return false}
            }
            rest,known:=sourceProgramCheckNames(nested,nextMap,ops,scopeActive);if !known{return false}
            errors=sourcewriterlist.Concat(errors,rest)
            return true // source callback false: no descent in this visitor
        }
    }else{
        error,known:=sourceProgramIdentifierUse(n,declarations);if !known{return false}
        if error.IsDefined(){errors=sourcewriterlist.AppendOne(errors,error.Get())}
    }
    if t,ok:=n.(*Trigger);ok&&sourceGeneratedTriggerMarked(t){return sourceLegacyTriggerForeach(t,visit)}
    if x,ok:=sourceOutlineVisitorMarked(n);ok{return sourceOutlineVisitorForeach(x,visit)}
    children,known:=sourceTranslatorFinalChildren(n);if !known||!children.known(){return false}
    if children.list.Known(){return sourcewriterlist.Forall(children.list,visit)}
    for i:=0;i<children.vector.Len();i++{if !visit(children.vector.At(i)){return false}}
    return true
 }
 if !visit(root){return no,false};return errors,true
}
func sourceProgramIdentifiers(p *Program)[]*ConsistencyError{
 if _,known:=ScopedSourceProgramFieldsOf(p);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program identifier owner"})}
 o:=p.sourceProgram
 result,known:=p.checkIdentifiers.GetQualified(func()([]*ConsistencyError,bool){
    ops,known:=sourceProgramDeclarationOps();if !known{return nil,false}
    empty,known:=scalachamp.EmptyMap(ops,scalachamp.HashMapFactory);if !known{return nil,false}
    errors,known:=sourceProgramCheckNames(p,empty,ops,make(map[Node]bool));if !known{return nil,false}
    o.identifierErrors=errors;return errors.Values(),true
 },func(v []*ConsistencyError)bool{return sourceProgramListMatches(o.identifierErrors,v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program identifiers"})};return result
}
