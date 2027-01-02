// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Pinned ArrayEncoding.scala30–37: actual ComponentParameter(len,elemT)
// case class. The eager serialize val is not a source product field.
package arrays

import (
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/translator/context"
    "gobra-direct/translator/library/embeddings"
    vpr "gobra-direct/viper/silver"
    "gobra-direct/util"
)

func sourceComponentParameterEqual(a,b *ComponentParameter)(bool,bool){
    if a==nil||b==nil{return false,false}
    if a==b{return true,true}
    if a.Len==nil||b.Len==nil{return false,false}
    if a.Len.Cmp(b.Len)!=0{return false,true}
    return in.ScopedSourceInternalTypeEqual(a.ElemT,b.ElemT)
}

func sourceComponentParameterHash(a *ComponentParameter)(uint32,bool){
    if a==nil{return 0,false}
    length,known:=util.ScalaBigIntValueHash(a.Len)
    if !known{return 0,false}
    elem,known:=in.ScopedSourceInternalTypeHash(a.ElemT)
    if !known{return 0,false}
    return util.ScalaCaseClassValueHash("ComponentParameter",length,elem)
}

func sourceComponentParameterSame(a,b *ComponentParameter)(bool,bool){
    if a==nil||b==nil{return false,false}
    return a==b,true
}

// The actual retained case-class occurrence domain used by the named
// array embedding and function caches, not the unrelated struct carrier.
func newSourceComponentParameterOps()*scalachamp.Ops[*ComponentParameter]{
    ops,known:=scalachamp.NewOps(sourceComponentParameterHash,sourceComponentParameterEqual,sourceComponentParameterSame)
    if !known{panic("source array ComponentParameter operations unavailable")}
    return ops
}

// Actual three ArrayEncoding FunctionGenerator owners have this exact
// ComponentParameter key domain. No arbitrary producer-supplied key policy.
func newArrayFunctionGenerator(sourceMode bool,gen func(*ComponentParameter,context.Context)*vpr.Function)context.FunctionGenerator[*ComponentParameter]{
    if sourceMode{return context.NewScopedSourceFunctionGenerator(newSourceComponentParameterOps(),gen)}
    return context.NewFunctionGenerator(gen)
}

// Both actual array component embeddings use the same reviewed concrete
// key domain, with one independently constructed key Ops owner per
// embedding and three distinct retained Map owners inside each.
func newArrayEmbedding(sourceMode bool,
    p func(vpr.Exp,*ComponentParameter)func(context.Context)vpr.Exp,
    t func(*ComponentParameter)func(context.Context)vpr.Type,
)embeddings.EmbeddingComponent[*ComponentParameter]{
    if sourceMode{return embeddings.NewScopedSourceEmbeddingComponentImpl(newSourceComponentParameterOps(),p,t)}
    return embeddings.NewEmbeddingComponentImpl(p,t)
}
