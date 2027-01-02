// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: Gobra AstPattern.scala and AmbiguityResolution.scala,
// baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Selected actual PDot constructors retain the original member path Vector.
// Other native pattern constructors and arbitrary native paths are unqualified.
package pattern

import (
    "reflect"

    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/resolution"
)

type sourcePatternPathWitness struct{
    self Pattern
    view resolution.SourceMemberPathView
    member st.Regular
}
func sourcePatternMemberRef(a,b st.Entity)bool{
    x,y:=reflect.ValueOf(a),reflect.ValueOf(b)
    return x.IsValid()&&y.IsValid()&&x.Type()==y.Type()&&x.Kind()==reflect.Pointer&&
        !x.IsNil()&&!y.IsNil()&&x.Pointer()==y.Pointer()
}
func sourcePatternPathFor(pair *resolution.SourceMemberPathPair,symb st.Regular)resolution.SourceMemberPathView{
    path,ok:=pair.PathView()
    if !ok||!sourcePatternMemberRef(pair.Member(),symb){panic("unqualified source PDot pattern path")}
    return path
}
func NewSourceFieldSelection(base ast.PExpression,id *ast.PIdnUse,pair *resolution.SourceMemberPathPair,symb st.StructMember)*FieldSelection{
    path:=sourcePatternPathFor(pair,symb)
    p:=NewFieldSelection(base,id,path.Values(),symb)
    p.sourcePath=sourcePatternPathWitness{self:p,view:path,member:symb}
    return p
}
func NewSourceReceivedMethod(base ast.PExpression,id *ast.PIdnUse,pair *resolution.SourceMemberPathPair,symb st.Method)*ReceivedMethod{
    path:=sourcePatternPathFor(pair,symb)
    p:=NewReceivedMethod(base,id,path.Values(),symb)
    p.sourcePath=sourcePatternPathWitness{self:p,view:path,member:symb}
    return p
}
func NewSourceMethodExpr(base ast.PType,id *ast.PIdnUse,pair *resolution.SourceMemberPathPair,symb st.Method)*MethodExpr{
    path:=sourcePatternPathFor(pair,symb)
    p:=NewMethodExpr(base,id,path.Values(),symb)
    p.sourcePath=sourcePatternPathWitness{self:p,view:path,member:symb}
    return p
}
func NewSourceReceivedPredicate(base ast.PExpression,id *ast.PIdnUse,pair *resolution.SourceMemberPathPair,symb st.MPredicate)*ReceivedPredicate{
    path:=sourcePatternPathFor(pair,symb)
    p:=NewReceivedPredicate(base,id,path.Values(),symb)
    p.sourcePath=sourcePatternPathWitness{self:p,view:path,member:symb}
    return p
}
func NewSourcePredicateExpr(base ast.PType,id *ast.PIdnUse,pair *resolution.SourceMemberPathPair,symb st.MPredicate)*PredicateExpr{
    path:=sourcePatternPathFor(pair,symb)
    p:=NewPredicateExpr(base,id,path.Values(),symb)
    p.sourcePath=sourcePatternPathWitness{self:p,view:path,member:symb}
    return p
}
func NewSourceBuiltInReceivedMethod(base ast.PExpression,id *ast.PIdnUse,pair *resolution.SourceMemberPathPair,symb *st.BuiltInMethod)*BuiltInReceivedMethod{
    path:=sourcePatternPathFor(pair,symb)
    p:=NewBuiltInReceivedMethod(base,id,path.Values(),symb)
    p.sourcePath=sourcePatternPathWitness{self:p,view:path,member:symb}
    return p
}
func NewSourceBuiltInMethodExpr(base ast.PType,id *ast.PIdnUse,pair *resolution.SourceMemberPathPair,symb *st.BuiltInMethod)*BuiltInMethodExpr{
    path:=sourcePatternPathFor(pair,symb)
    p:=NewBuiltInMethodExpr(base,id,path.Values(),symb)
    p.sourcePath=sourcePatternPathWitness{self:p,view:path,member:symb}
    return p
}
func NewSourceBuiltInReceivedPredicate(base ast.PExpression,id *ast.PIdnUse,pair *resolution.SourceMemberPathPair,symb *st.BuiltInMPredicate)*BuiltInReceivedPredicate{
    path:=sourcePatternPathFor(pair,symb)
    p:=NewBuiltInReceivedPredicate(base,id,path.Values(),symb)
    p.sourcePath=sourcePatternPathWitness{self:p,view:path,member:symb}
    return p
}
func NewSourceBuiltInPredicateExpr(base ast.PType,id *ast.PIdnUse,pair *resolution.SourceMemberPathPair,symb *st.BuiltInMPredicate)*BuiltInPredicateExpr{
    path:=sourcePatternPathFor(pair,symb)
    p:=NewBuiltInPredicateExpr(base,id,path.Values(),symb)
    p.sourcePath=sourcePatternPathWitness{self:p,view:path,member:symb}
    return p
}
// A selected caller may retain the source Vector only from the exact
// constructed pattern and unchanged native field projection.
func SourcePatternMemberPath(p Pattern)(resolution.SourceMemberPathView,bool){
    var w sourcePatternPathWitness
    var path []resolution.MemberPath
    var member st.Regular
    switch x:=p.(type){
    case *FieldSelection:if x==nil{return resolution.SourceMemberPathView{},false};w,path,member=x.sourcePath,x.Path,x.Symb
    case *ReceivedMethod:if x==nil{return resolution.SourceMemberPathView{},false};w,path,member=x.sourcePath,x.Path,x.Symb
    case *MethodExpr:if x==nil{return resolution.SourceMemberPathView{},false};w,path,member=x.sourcePath,x.Path,x.Symb
    case *ReceivedPredicate:if x==nil{return resolution.SourceMemberPathView{},false};w,path,member=x.sourcePath,x.Path,x.Symb
    case *PredicateExpr:if x==nil{return resolution.SourceMemberPathView{},false};w,path,member=x.sourcePath,x.Path,x.Symb
    case *BuiltInReceivedMethod:if x==nil{return resolution.SourceMemberPathView{},false};w,path,member=x.sourcePath,x.Path,x.Symb
    case *BuiltInMethodExpr:if x==nil{return resolution.SourceMemberPathView{},false};w,path,member=x.sourcePath,x.Path,x.Symb
    case *BuiltInReceivedPredicate:if x==nil{return resolution.SourceMemberPathView{},false};w,path,member=x.sourcePath,x.Path,x.Symb
    case *BuiltInPredicateExpr:if x==nil{return resolution.SourceMemberPathView{},false};w,path,member=x.sourcePath,x.Path,x.Symb
    default:return resolution.SourceMemberPathView{},false
    }
    if w.self!=p||!sourcePatternMemberRef(w.member,member)||!w.view.MatchesProjection(path){return resolution.SourceMemberPathView{},false}
    return w.view,true
}
