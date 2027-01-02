// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
//
// BaseProperty.scala14–78. Selected actual PropertyResult(Some/None)
// and retained source reason Vector. Source factory/concat/fold only;
// no inverse promotion of arbitrary native PropertyResult reasons.
package property

import (
    ast "gobra-direct/ast/frontend"
    "strings"
    "unicode/utf8"
)
type sourcePropertyReasonCell struct{_ byte}
type sourcePropertyReasonVector struct{
    identity any
    values []string
}
type sourcePropertyResultCell struct{
    opt ast.SourceAstOption[sourcePropertyReasonVector]
}
type ScopedSourcePropertyResult struct{cell *sourcePropertyResultCell}
type sourcePropertyResultUnavailable struct{}
func(sourcePropertyResultUnavailable)Error()string{return "unresolved source PropertyResult"}

func sourceEmptyReasons()sourcePropertyReasonVector{
    return sourcePropertyReasonVector{identity:ast.SourceCanonicalVector0Reference()}
}
func(v sourcePropertyReasonVector)check(){
    if len(v.values)==0{
        if v.identity!=ast.SourceCanonicalVector0Reference(){panic(sourcePropertyResultUnavailable{})}
    }else{
        cell,ok:=v.identity.(*sourcePropertyReasonCell)
        if !ok||cell==nil{panic(sourcePropertyResultUnavailable{})}
    }
}
func sourceReasonConcat(left,right sourcePropertyReasonVector)sourcePropertyReasonVector{
    right.check()
    left.check()
    if len(right.values)==0{return left}
    if len(left.values)==0{return right}
    if int64(len(left.values))+int64(len(right.values))>int64(1<<31-1){panic(sourcePropertyResultUnavailable{})}
    values:=make([]string,0,len(left.values)+len(right.values))
    values=append(values,left.values...)
    values=append(values,right.values...)
    return sourcePropertyReasonVector{identity:&sourcePropertyReasonCell{},values:values}
}
func sourcePropertyResult(opt ast.SourceAstOption[sourcePropertyReasonVector])ScopedSourcePropertyResult{
    return ScopedSourcePropertyResult{cell:&sourcePropertyResultCell{opt:opt}}
}
func(r ScopedSourcePropertyResult)opt()ast.SourceAstOption[sourcePropertyReasonVector]{
    if r.cell==nil{panic(sourcePropertyResultUnavailable{})}
    return r.cell.opt
}
func ScopedSourceSuccessProp()ScopedSourcePropertyResult{
    return sourcePropertyResult(ast.NewSourceAstNone[sourcePropertyReasonVector]())
}
// Exact errorProp() default Vector.empty: Some(empty) is failed, not None.
func ScopedSourceErrorPropEmpty()ScopedSourcePropertyResult{
    return sourcePropertyResult(ast.NewSourceAstSome(sourceEmptyReasons()))
}
func ScopedSourceFailedProp(label func()string,cond bool)ScopedSourcePropertyResult{
    if !cond{return ScopedSourceSuccessProp()}
    if label==nil{panic(sourcePropertyResultUnavailable{})}
    text:=label()
    if !utf8.ValidString(text){panic(sourcePropertyResultUnavailable{})}
    v:=sourcePropertyReasonVector{identity:&sourcePropertyReasonCell{},values:[]string{text}}
    return sourcePropertyResult(ast.NewSourceAstSome(v))
}
func(r ScopedSourcePropertyResult)Holds()bool{return r.opt().IsEmpty()}
func(r ScopedSourcePropertyResult)And(other ScopedSourcePropertyResult)ScopedSourcePropertyResult{
    // Original (opt,other.opt) match; all arms allocate a fresh
    // PropertyResult, and Some arms allocate a fresh Option even
    // when retaining the exact existing reason Vector.
    l,rr:=r.opt(),other.opt()
    if !l.IsEmpty(){
        lv:=l.Get();lv.check()
        if !rr.IsEmpty(){
            rv:=rr.Get()
            return sourcePropertyResult(ast.NewSourceAstSome(sourceReasonConcat(lv,rv)))
        }
        return sourcePropertyResult(ast.NewSourceAstSome(lv))
    }
    if !rr.IsEmpty(){
        rv:=rr.Get();rv.check()
        return sourcePropertyResult(ast.NewSourceAstSome(rv))
    }
    return ScopedSourceSuccessProp()
}
func(r ScopedSourcePropertyResult)Or(other ScopedSourcePropertyResult)ScopedSourcePropertyResult{
    l,rr:=r.opt(),other.opt()
    if !l.IsEmpty()&&!rr.IsEmpty(){
        return sourcePropertyResult(ast.NewSourceAstSome(sourceReasonConcat(l.Get(),rr.Get())))
    }
    return ScopedSourceSuccessProp()
}
func(r ScopedSourcePropertyResult)AsResult(label func()string)ScopedSourcePropertyResult{
    // Original opt.fold(successProp)(reasons => failedProp(...)).
    // Do not demand a by-name label on successful result.
    opt:=r.opt()
    if opt.IsEmpty(){return ScopedSourceSuccessProp()}
    reasons:=opt.Get()
    reasons.check()
    return ScopedSourceFailedProp(func()string{
        if label==nil{panic(sourcePropertyResultUnavailable{})}
        if len(reasons.values)==0{return label()}
        return label()+"\n\treason: "+strings.Join(reasons.values,"\n\treason: ")
    },true)
}
// Actual original asError's selected label construction, before the
// caller's source Message factory; no generic native source identity.
func(r ScopedSourcePropertyResult)ScopedSourceErrorText()(string,bool){
    opt:=r.opt()
    if opt.IsEmpty(){return "",false}
    reasons:=opt.Get();reasons.check()
    switch len(reasons.values){
    case 0:return "",true
    case 1:return reasons.values[0],true
    default:
        prefix:="\n\terror: "
        return "multiple errors:"+prefix+strings.Join(reasons.values,prefix),true
    }
}
// Final legacy PropertyResult projection only, not source ownership.
func(r ScopedSourcePropertyResult)NativeProjection()PropertyResult{
    opt:=r.opt()
    if opt.IsEmpty(){return NewPropertyResult(nil,false)}
    reasons:=opt.Get();reasons.check()
    return NewPropertyResult(append([]string(nil),reasons.values...),true)
}


// Original asReason (not asResult): successful None never demands msg;
// failure reads reasons before by-name msg, then returns the actual label
// without constructing an intermediate PropertyResult or reason Vector.
func(r ScopedSourcePropertyResult)ScopedSourceReasonText(msg func()string)(string,bool){
    opt:=r.opt()
    if opt.IsEmpty(){return "",false}
    reasons:=opt.Get();reasons.check()
    if msg==nil{panic(sourcePropertyResultUnavailable{})}
    if len(reasons.values)==0{return msg(),true}
    return msg()+"\n\treason: "+strings.Join(reasons.values,"\n\treason: "),true
}
