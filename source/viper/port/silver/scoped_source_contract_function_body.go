// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Consistency.scala167–177 actual selected source function body checks.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceContractNoClassError(e Exp,match func(Node)bool,message string)(sourcewriterlist.List[*ConsistencyError],bool){
 ok,k:=sourceSelectedNoClass(e,match)
 return sourceContractError(ok,k,func()string{return message},e.Pos)
}
func sourceContractNoOldError(e Exp,message string)(sourcewriterlist.List[*ConsistencyError],bool){
 return sourceContractNoClassError(e,func(n Node)bool{_,ok:=n.(*Old);return ok},message)
}
func sourceContractBodyList(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 var no sourcewriterlist.List[*ConsistencyError]
 result:=sourcewriterlist.Nil[*ConsistencyError]()
 add:=func(match func(Node)bool,message string)bool{
    ok,k:=sourceSelectedNoClass(e,match);if !k{return false}
    if !ok{result=sourcewriterlist.AppendOne(result,NewConsistencyError(message,e.Pos()))}
    return true
 }
 // Actual original s :+= only on each independent failed guard.
 if !add(func(n Node)bool{_,ok:=n.(*Old);return ok},"Old expressions are not allowed in functions bodies."){return no,false}
 if !add(func(n Node)bool{_,ok:=n.(*Result);return ok},"Result expressions are not allowed in functions bodies."){return no,false}
 if !add(func(n Node)bool{_,ok:=n.(*ForPerm);return ok},"Function bodies are not allowed to contain forperm expressions"){return no,false}
 if !add(func(n Node)bool{_,ok:=n.(*CurrentPerm);return ok},"Function bodies are not allowed to contain perm expressions"){return no,false}
 pure,k:=sourceCheckPureList(e);if !k{return no,false}
 return sourcewriterlist.Concat(result,pure),true
}
func sourceContractNoPermPostList(e Exp)(sourcewriterlist.List[*ConsistencyError],bool){
 ok,k:=sourceSelectedNoClass(e,func(n Node)bool{_,ok:=n.(*CurrentPerm);return ok});if !k{return sourcewriterlist.List[*ConsistencyError]{},false}
 if ok{ok,k=sourceSelectedNoClass(e,func(n Node)bool{_,ok:=n.(*ForPerm);return ok})}
 return sourceContractError(ok,k,func()string{return "perm and forperm expressions are not allowed in function postconditions"},e.Pos)
}
