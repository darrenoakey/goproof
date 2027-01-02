// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/embeddings/EmbeddingComponent.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Every Viper name is bound to the flat gobra-direct/viper/silver package; concrete nodes are pointers.
//
// Translation notes:
//   - Scala's curried parameter lists are flattened; the default arguments (NoPosition, NoInfo, NoTrafos) are explicit.
//   - ordinary Map owners retain rt.Map; the selected source owner takes
//     the actual reviewed typed key law. Serialization remains only for
//     generated member names in the selected source mode.
//
// Provisional dependencies, all in other Gobra files:
//   - translator/library Generator: Finalize has to take func(silver.Member).
//   - translator/context Context: has to use the flat silver types.
//   - translator/util Synthesized: func(silver.Position, silver.Info, silver.ErrorTrafo) T.
//   - INTEGRATION: arrays.ComponentParameter has a field Serialize; it has to become a method to satisfy
//     EmbeddingParameter.
package embeddings

import (
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourceoption"
	"fmt"

	"gobra-direct/viper/deps/scalachamp"
	"gobra-direct/translator/context"
	"gobra-direct/translator/library"
	"gobra-direct/translator/names"
	"gobra-direct/translator/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// EmbeddingParameter mirrors trait EmbeddingParameter.
type EmbeddingParameter interface {
	Serialize() string
}

// EmbeddingComponent creates an embedded type E that is made up of all elements of 't' that satisfy 'p',
// where 't' and 'p' are parametrized by an instance of P.
type EmbeddingComponent[P EmbeddingParameter] interface {
	library.Generator

	// Typ returns the embedded type E.
	Typ(id P, ctx context.Context) vpr.Type

	// Box takes 'x' (element of 't'('id')), checks that 'x' satisfies 'p'('x', 'id'), and embeds 'x' into E
	Box(x vpr.Exp, id P, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) *vpr.FuncApp

	// Unbox extracts 'y' (element of E) back into 't'('id'). The result satisfies 'p'(_, 'id').
	Unbox(y vpr.Exp, id P, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) *vpr.FuncApp
}

// One immutable cell of EmbeddingComponent.Impl.generatedMember.
type embeddingMemberCons struct {
    head vpr.Member
    tail *embeddingMemberCons
}

// EmbeddingComponentImpl mirrors class EmbeddingComponent.Impl.
type EmbeddingComponentImpl[P EmbeddingParameter] struct {
	p func(vpr.Exp, P) func(context.Context) vpr.Exp
	t func(P) func(context.Context) vpr.Type

	// generatedMember is the actual newest-first source List.
	generatedMember *embeddingMemberCons
	genDomainMap    embeddingCache[P,*vpr.Domain]
	genBoxFuncMap   embeddingCache[P,*vpr.Function]
	genUnboxFuncMap embeddingCache[P,*vpr.Function]
}

// NewEmbeddingComponentImpl creates the embedding of the elements of t that satisfy p.
func NewEmbeddingComponentImpl[P EmbeddingParameter](
	p func(vpr.Exp, P) func(context.Context) vpr.Exp,
	t func(P) func(context.Context) vpr.Type,
) *EmbeddingComponentImpl[P] {
	return &EmbeddingComponentImpl[P]{
		p:               p,
		t:               t,
		genDomainMap:    &legacyEmbeddingCache[P,*vpr.Domain]{values:rt.EmptyMap[P, *vpr.Domain]()},
		genBoxFuncMap:   &legacyEmbeddingCache[P,*vpr.Function]{values:rt.EmptyMap[P, *vpr.Function]()},
		genUnboxFuncMap: &legacyEmbeddingCache[P,*vpr.Function]{values:rt.EmptyMap[P, *vpr.Function]()},
	}
}

// Actual map value domain of EmbeddingComponent.Impl: Domain or Function
// references. No general Member equality or value fallback.
type embeddingCacheValue interface{*vpr.Domain|*vpr.Function}
type embeddingCache[P EmbeddingParameter,V embeddingCacheValue] interface{
    getOrElse(P,func()V)V
    apply(P)V
    put(P,V)
}
type legacyEmbeddingCache[P EmbeddingParameter,V embeddingCacheValue] struct{values rt.Map[P,V]}
func(c *legacyEmbeddingCache[P,V])getOrElse(k P,otherwise func()V)V{return c.values.GetOrElse(k,otherwise)}
func(c *legacyEmbeddingCache[P,V])apply(k P)V{return c.values.Apply(k)}
func(c *legacyEmbeddingCache[P,V])put(k P,v V){c.values=c.values.Updated(k,v)}

type sourceEmbeddingCache[P EmbeddingParameter,V embeddingCacheValue] struct{values scalachamp.Map[P,V]}
func newSourceEmbeddingCache[P EmbeddingParameter,V embeddingCacheValue](keys *scalachamp.Ops[P])*sourceEmbeddingCache[P,V]{
    ops,known:=scalachamp.NewMapOps(keys,func(a,b V)(bool,bool){
        var zero V
        if a==zero||b==zero{return false,false}
        return a==b,true
    })
    if !known{panic("source embedding Map operations unavailable")}
    values,known:=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)
    if !known{panic("source embedding Map initialization unavailable")}
    return &sourceEmbeddingCache[P,V]{values:values}
}
func(c *sourceEmbeddingCache[P,V])getOrElse(k P,otherwise func()V)V{
    value,found,known:=c.values.Get(k)
    if !known{panic("source embedding Map.getOrElse unavailable")}
    if found{return value};return otherwise()
}
func(c *sourceEmbeddingCache[P,V])apply(k P)V{
    value,found,known:=c.values.Get(k)
    // In the actual getOrElse body this is the post-genTriple Map.apply.
    // A missing binding is technical here; generic source NoSuchElementException
    // interpolation is not invented.
    if !known||!found{panic("source embedding Map.apply binding unavailable")}
    return value
}
func(c *sourceEmbeddingCache[P,V])put(k P,v V){
    next,known:=c.values.Updated(k,v)
    if !known{panic("source embedding Map.updated unavailable")}
    c.values=next
}

// Only the actual named source embedding producer may supply its
// independently reviewed key domain; three separate immutable owners.
func NewScopedSourceEmbeddingComponentImpl[P EmbeddingParameter](
    keys *scalachamp.Ops[P],
    p func(vpr.Exp,P)func(context.Context)vpr.Exp,
    t func(P)func(context.Context)vpr.Type,
)*EmbeddingComponentImpl[P]{
    return &EmbeddingComponentImpl[P]{
        p:p,t:t,
        genDomainMap:newSourceEmbeddingCache[P,*vpr.Domain](keys),
        genBoxFuncMap:newSourceEmbeddingCache[P,*vpr.Function](keys),
        genUnboxFuncMap:newSourceEmbeddingCache[P,*vpr.Function](keys),
    }
}

// Finalize emits the generated members, newest first.
func (c *EmbeddingComponentImpl[P]) Finalize(addMemberFn func(vpr.Member)) {
	for cell:=c.generatedMember;cell!=nil;cell=cell.tail {
		addMemberFn(cell.head)
	}
}

// Typ returns the embedded type E.
func (c *EmbeddingComponentImpl[P]) Typ(id P, ctx context.Context) vpr.Type {
    if c.sourceEmbeddingMode(){return sourceEmbeddingDomainType(c.getDomain(id,ctx))}
	return vpr.DomainTypeObj.Apply(c.getDomain(id, ctx), rt.EmptyMap[*vpr.TypeVar, vpr.Type]())
}

// Box takes 'x' (element of 't'('id')), checks that 'x' satisfies 'p'('x', 'id'), and embeds 'x' into E
func (c *EmbeddingComponentImpl[P]) Box(x vpr.Exp, id P, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) *vpr.FuncApp {
    if c.sourceEmbeddingMode(){
        f:=c.getBoxFunc(id,ctx);args:=sourcewriterlist.Literal(x)
        result,known:=vpr.ScopedSourceFuncAppListApply(f,args,pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source embedding Box app"})};return result
    }
	return vpr.FuncAppObj.Apply(c.getBoxFunc(id, ctx), []vpr.Exp{x}, pos, info, errT)
}

// Unbox extracts 'y' (element of E) back into 't'('id'). The result satisfies 'p'(_, 'id').
func (c *EmbeddingComponentImpl[P]) Unbox(y vpr.Exp, id P, pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo, ctx context.Context) *vpr.FuncApp {
    if c.sourceEmbeddingMode(){
        f:=c.getUnboxFunc(id,ctx);args:=sourcewriterlist.Literal(y)
        result,known:=vpr.ScopedSourceFuncAppListApply(f,args,pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source embedding Unbox app"})};return result
    }
	return vpr.FuncAppObj.Apply(c.getUnboxFunc(id, ctx), []vpr.Exp{y}, pos, info, errT)
}

func (c *EmbeddingComponentImpl[P]) getDomain(x P, ctx context.Context) *vpr.Domain {
	return c.genDomainMap.getOrElse(x, func() *vpr.Domain {
		c.genTriple(x, ctx)
		return c.genDomainMap.apply(x)
	})
}

func (c *EmbeddingComponentImpl[P]) getBoxFunc(x P, ctx context.Context) *vpr.Function {
	return c.genBoxFuncMap.getOrElse(x, func() *vpr.Function {
		c.genTriple(x, ctx)
		return c.genBoxFuncMap.apply(x)
	})
}

func (c *EmbeddingComponentImpl[P]) getUnboxFunc(x P, ctx context.Context) *vpr.Function {
	return c.genUnboxFuncMap.getOrElse(x, func() *vpr.Function {
		c.genTriple(x, ctx)
		return c.genUnboxFuncMap.apply(x)
	})
}

// genTriple generates domain, box function, and unbox function:
// note that the function names of box and unbox depends not just on P but also the embedded type E (represented by `NT` below)
//
//	domain N{}
//
//	function boxNT(x: T): N
//	  requires p(x)
//	  ensures  unbox(result) == x
//	  decreases
//
//	function unboxNT(y: N): T
//	  ensures p(result) && boxN(result) == y
//	  decreases
func (c *EmbeddingComponentImpl[P]) genTriple(id P, ctx context.Context) {
	noPos, noInfo, noTrafos := vpr.NoPosition, vpr.NoInfo, vpr.NoTrafos

    domainName:=fmt.Sprintf("%s_%s",names.EmbeddingDomain,id.Serialize())
    var domain *vpr.Domain
    sourceMode:=c.sourceEmbeddingMode()
    if sourceMode{
        fs:=sourcewriterlist.Nil[*vpr.DomainFunc]()
        axs:=sourcewriterlist.Nil[vpr.DomainAxiom]()
        tv:=sourcewriterlist.Nil[*vpr.TypeVar]()
        var known bool
        domain,known=vpr.NewScopedSourceListDomain(domainName,vpr.ScopedSourceDomainListFields{Functions:fs,Axioms:axs,TypVars:tv},noPos,noInfo,noTrafos)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source embedding Domain"})}
    }else{
        domain=vpr.NewDomain(domainName,[]*vpr.DomainFunc{},[]vpr.DomainAxiom{},[]*vpr.TypeVar{},rt.None[rt.Map[string,string]](),noPos,noInfo,noTrafos)
    }

	// embedded type
	T := c.t(id)(ctx)
    var N *vpr.DomainType
    if sourceMode{N=sourceEmbeddingDomainType(domain)}else{N=vpr.DomainTypeObj.Apply(domain,rt.EmptyMap[*vpr.TypeVar,vpr.Type]())}
	x := vpr.NewLocalVarDecl("x", T, noPos, noInfo, noTrafos)
	y := vpr.NewLocalVarDecl("y", N, noPos, noInfo, noTrafos)

	boxName := fmt.Sprintf("%s_%s_%s", names.EmbeddingBoxFunc, N.DomainName(), names.SerializeViperType(T))
	unboxName := fmt.Sprintf("%s_%s_%s", names.EmbeddingUnboxFunc, N.DomainName(), names.SerializeViperType(T))

    if sourceMode{
        box,unbox:=c.sourceEmbeddingFunctions(id,ctx,T,N,x,y,boxName,unboxName)
        // Original exact publication order, after both constructor vals.
        c.generatedMember=&embeddingMemberCons{head:domain,tail:c.generatedMember}
        c.genDomainMap.put(id,domain)
        c.generatedMember=&embeddingMemberCons{head:box,tail:c.generatedMember}
        c.genBoxFuncMap.put(id,box)
        c.generatedMember=&embeddingMemberCons{head:unbox,tail:c.generatedMember}
        c.genUnboxFuncMap.put(id,unbox)
        return
    }
	boxApp := func(arg vpr.Exp) *vpr.FuncApp {
		return vpr.NewFuncApp(boxName, []vpr.Exp{arg}, noPos, noInfo, y.Typ(), noTrafos)
	}
	unboxApp := func(arg vpr.Exp) *vpr.FuncApp {
		return vpr.NewFuncApp(unboxName, []vpr.Exp{arg}, noPos, noInfo, x.Typ(), noTrafos)
	}
	assumedToTerminate := func() vpr.Exp {
		return util.Synthesized(func(pos vpr.Position, info vpr.Info, errT vpr.ErrorTrafo) vpr.Exp {
			return vpr.NewDecreasesWildcard(rt.None[vpr.Exp](), pos, info, errT)
		}, "This function is assumed to terminate")
	}

	box := vpr.NewFunction(
		boxName,
		[]*vpr.LocalVarDecl{x},
		N,
		[]vpr.Exp{
			c.p(x.LocalVar(), id)(ctx),
			assumedToTerminate(),
		},
		[]vpr.Exp{vpr.NewEqCmp(unboxApp(vpr.NewResult(N, noPos, noInfo, noTrafos)), x.LocalVar(), noPos, noInfo, noTrafos)},
		rt.None[vpr.Exp](), // body = None
		noPos, noInfo, noTrafos,
	)

	unbox := vpr.NewFunction(
		unboxName,
		[]*vpr.LocalVarDecl{y},
		T,
		[]vpr.Exp{assumedToTerminate()},
		[]vpr.Exp{
			c.p(vpr.NewResult(T, noPos, noInfo, noTrafos), id)(ctx),
			vpr.NewEqCmp(boxApp(vpr.NewResult(T, noPos, noInfo, noTrafos)), y.LocalVar(), noPos, noInfo, noTrafos),
		},
		rt.None[vpr.Exp](), // body = None
		noPos, noInfo, noTrafos,
	)

	c.generatedMember = &embeddingMemberCons{head:domain,tail:c.generatedMember}
	c.genDomainMap.put(id,domain)
	c.generatedMember = &embeddingMemberCons{head:box,tail:c.generatedMember}
	c.genBoxFuncMap.put(id,box)
	c.generatedMember = &embeddingMemberCons{head:unbox,tail:c.generatedMember}
	c.genUnboxFuncMap.put(id,unbox)
}

func(c *EmbeddingComponentImpl[P]) sourceEmbeddingMode()bool{
 _,domain:=c.genDomainMap.(*sourceEmbeddingCache[P,*vpr.Domain])
 _,box:=c.genBoxFuncMap.(*sourceEmbeddingCache[P,*vpr.Function])
 _,unbox:=c.genUnboxFuncMap.(*sourceEmbeddingCache[P,*vpr.Function])
 if domain!=box||domain!=unbox{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"mixed source embedding cache ownership"})}
 return domain
}
func sourceEmbeddingDomainType(domain *vpr.Domain)*vpr.DomainType{
 typ,known:=vpr.NewScopedSourceEmptyDomainTypeOf(domain,vpr.ScopedSourceDomainEmptyTypeMap())
 if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source embedding DomainType"})};return typ
}
func sourceEmbeddingFunction(name string,typ vpr.Type,args sourcewriterlist.List[*vpr.LocalVarDecl],pres,posts sourcewriterlist.List[vpr.Exp],body sourceoption.Option[vpr.Exp])*vpr.Function{
 f,known:=vpr.NewScopedSourceLibraryFunction(name,typ,vpr.ScopedSourceLibraryFunctionFields{Args:args,Pres:pres,Posts:posts,Body:body},vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos)
 if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source embedding Function"})};return f
}
func(c *EmbeddingComponentImpl[P]) sourceEmbeddingFunctions(id P,ctx context.Context,T vpr.Type,N *vpr.DomainType,x,y *vpr.LocalVarDecl,boxName,unboxName string)(*vpr.Function,*vpr.Function){
 noPos,noInfo,noTrafos:=vpr.NoPosition,vpr.NoInfo,vpr.NoTrafos
 boxApp:=func(arg vpr.Exp)*vpr.FuncApp{
    args:=sourcewriterlist.Literal(arg)
    result,known:=vpr.ScopedSourceNewFuncAppList(boxName,args,noPos,noInfo,y.Typ(),noTrafos)
    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source embedding boxApp"})};return result
 }
 unboxApp:=func(arg vpr.Exp)*vpr.FuncApp{
    args:=sourcewriterlist.Literal(arg)
    result,known:=vpr.ScopedSourceNewFuncAppList(unboxName,args,noPos,noInfo,x.Typ(),noTrafos)
    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source embedding unboxApp"})};return result
 }
 assumedToTerminate:=func()vpr.Exp{
    return util.Synthesized(func(pos vpr.Position,info vpr.Info,errT vpr.ErrorTrafo)vpr.Exp{
        result,known:=vpr.NewScopedSourceDecreasesWildcard(sourceoption.None[vpr.Exp](),pos,info,errT)
        if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source embedding decreases wildcard"})};return result
    },"This function is assumed to terminate")
 }
 // Actual separately built primary fields in each original constructor.
 boxArgs:=sourcewriterlist.Literal(x)
 boxPres:=sourcewriterlist.Literal(c.p(x.LocalVar(),id)(ctx),assumedToTerminate())
 boxPosts:=sourcewriterlist.Literal[vpr.Exp](vpr.NewEqCmp(unboxApp(vpr.NewResult(N,noPos,noInfo,noTrafos)),x.LocalVar(),noPos,noInfo,noTrafos))
 box:=sourceEmbeddingFunction(boxName,N,boxArgs,boxPres,boxPosts,sourceoption.None[vpr.Exp]())
 unboxArgs:=sourcewriterlist.Literal(y)
 unboxPres:=sourcewriterlist.Literal(assumedToTerminate())
 unboxPosts:=sourcewriterlist.Literal[vpr.Exp](c.p(vpr.NewResult(T,noPos,noInfo,noTrafos),id)(ctx),vpr.NewEqCmp(boxApp(vpr.NewResult(T,noPos,noInfo,noTrafos)),y.LocalVar(),noPos,noInfo,noTrafos))
 unbox:=sourceEmbeddingFunction(unboxName,T,unboxArgs,unboxPres,unboxPosts,sourceoption.None[vpr.Exp]())
 return box,unbox
}
