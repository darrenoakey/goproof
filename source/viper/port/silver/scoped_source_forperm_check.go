// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Expression.scala708–718 original four independent check regions,
// strict left-assoc List concat, original body contains[PermExp].
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceForPermExists(n Node,match func(Node)bool,active map[Node]bool)(bool,bool){
    if !sourcePureFunctionNodeOwned(n)||active[n]{return false,false}
    // Original existsDefined evaluates current PF before any child.
    if match(n){return true,true}
    active[n]=true;defer delete(active,n)
    children,k:=sourceTranslatorFinalChildren(n);if !k||!children.known(){return false,false}
    found,valid:=false,true
    next:=func(child Node)bool{
        yes,k:=sourceForPermExists(child,match,active)
        if !k{valid=false;return false}
        if yes{found=true;return false}
        return true
    }
    if children.list.Known(){sourcewriterlist.Forall(children.list,next)}else{
        for i:=0;i<children.vector.Len();i++{if !next(children.vector.At(i)){break}}
    }
    return found,valid
}
func sourceForPermCheckBody(body Exp)(sourcewriterlist.List[*ConsistencyError],bool){
    no:=sourcewriterlist.Nil[*ConsistencyError]()
    // First original body subtype, then actual repeated typ string
    // and position ONLY on failing branch.
    valid,k:=sourceQuantifiedBoolSubtype(body);if !k{return no,false}
    result:=no
    if !valid{
        d,k:=sourcePrettyType(body.Typ(),make(map[Type]bool));if !k{return no,false}
        message:="Body of forperm quantifier must be of Bool type, but found "+sourcePrettyLayout(75,d)+"."
        result=sourcewriterlist.Literal(NewConsistencyError(message,body.Pos()))
    }
    // Independent Consistency.checkPure original isPure lazy, then
    // actual source expression formatter only on impure failure.
    pure,k:=sourceQuantifiedPure(body);if !k{return no,false}
    second:=no
    if !pure{
        d,k:=sourcePrettyExpDoc(body,make(map[Exp]bool));if !k{return no,false}
        message:=sourcePrettyLayout(75,d)+" is non pure and appears where only pure expressions are allowed."
        second=sourcewriterlist.Literal(NewConsistencyError(message,body.Pos()))
    }
    result=sourcewriterlist.Concat(result,second)
    // Original noPerm matches CurrentPerm (not PermExp).
    has,k:=sourceForPermExists(body,func(n Node)bool{_,yes:=n.(*CurrentPerm);return yes},make(map[Node]bool));if !k{return no,false}
    third:=no
    if has{third=sourcewriterlist.Literal(NewConsistencyError("Body of forperm quantifier is not allowed to contain perm expressions.",body.Pos()))}
    result=sourcewriterlist.Concat(result,third)
    has,k=sourceForPermExists(body,func(n Node)bool{_,yes:=n.(*ForPerm);return yes},make(map[Node]bool));if !k{return no,false}
    fourth:=no
    if has{fourth=sourcewriterlist.Literal(NewConsistencyError("Body of forperm quantifier is not allowed to contain nested forperm expressions.",body.Pos()))}
    return sourcewriterlist.Concat(result,fourth),true
}
func sourceForPermCheck(x *ForPerm)[]*ConsistencyError{
    o,k:=sourceForPermFields(x);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ForPerm check owner"})}
    // Same original concrete lazy check, source List retained under
    // its existing synchronization and native projection validation.
    result,k:=x.check.GetQualified(func()([]*ConsistencyError,bool){
        actual,k:=sourceForPermCheckBody(o.body);if !k{return nil,false}
        o.check=actual
        return actual.Values(),true
    },func(native []*ConsistencyError)bool{return sourceProgramListMatches(o.check,native)})
    if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ForPerm check"})}
    return result
}
func sourceForPermValid(x *ForPerm)(bool,bool){
    o,k:=sourceForPermFields(x);if !k{return false,false}
    has,k:=sourceForPermExists(o.body,func(n Node)bool{_,yes:=n.(PermExp);return yes},make(map[Node]bool))
    return !has,k
}
