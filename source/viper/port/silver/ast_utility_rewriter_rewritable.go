// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/ast/utility/rewriter/Rewritable.scala

package silver

import (
	"fmt"
    "reflect"

	"gobra-direct/viper/rt"
)

type HasExtraValList interface {
	GetExtraVals() []any
}
type HasExtraVars interface {
	CopyExtraVars(from any)
}

// Constructible replaces the reflective access to a class's primary constructor
// (upstream: RewritableObj.primaryConstructors). args are the arguments of all
// parameter lists, flattened.
type Constructible interface {
	ConstructFrom(args []any) any
}

// RewritableObjT is the companion of Rewritable. Its reflection mirror and
// constructor cache are replaced by the static Constructible interface.
type RewritableObjT struct{ _ byte }

var RewritableObj = &RewritableObjT{}

func (*RewritableObjT) primaryConstructors(x Rewritable) func(args []any) any {
	c, ok := x.(Constructible)
	if !ok {
		panic(rt.NewRuntimeException(fmt.Sprintf("no primary constructor for %T", x)))
	}
	return c.ConstructFrom
}

// Rewritable provides an interface that specifies which methods are required for the rewriter to work with.
// For classes that implement product (especially case classes) everything is already implemented here and
// one only has to extend this base class.
type Rewritable interface {
	rt.Product
	Is_Rewritable()
	Children() []any
	WithChildren(children []any, pos rt.Option[rt.Tuple2[Position, Position]], forceRewrite bool) Rewritable
	Meta() rt.Tuple3[Position, Info, ErrorTrafo]
	WithMeta(posInfoTrafo rt.Tuple3[Position, Info, ErrorTrafo]) Rewritable
	InitProperties()
}

type RewritableBase struct {
	rt.SelfHolder
	children rt.Lazy[[]any]
}

func (*RewritableBase) Is_Rewritable() {}

func (b *RewritableBase) Children() []any {
    if s,ok:=b.Self().(*Seqn);ok&&s.sourceTerminationSeqn!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Seqn native children held"})}
    if m,ok:=b.Self().(*Method);ok&&m.sourceTerminationMethod!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Method native children held"})}
	return b.children.Get(func() []any { return b.Self().(rt.Product).ProductElements() })
}

func (b *RewritableBase) WithChildren(children []any, pos rt.Option[rt.Tuple2[Position, Position]], forceRewrite bool) Rewritable {
	self := b.Self().(Rewritable)
    if l,ok:=self.(*Let);ok&&l.sourceLet!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Let generic children"})}
    if e,ok:=self.(Exp);ok&&sourceDerivedCollectionMarked(e){panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection generic children"})}
    if app,ok:=self.(*BackendFuncApp);ok&&sourceBackendAppMarked(app){panic(SourceAnnotationInfoUnavailable{Stage:"actual source BackendFuncApp generic children"})}
    if t,ok:=self.(*BackendType);ok&&sourceBackendTypeMarked(t){panic(SourceAnnotationInfoUnavailable{Stage:"actual source BackendType native children"})}
    if e,ok:=self.(Exp);ok&&sourceExplicitCollectionMarked(e){panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit collection generic children rewrite"})}
    if p,ok:=self.(*Program);ok&&ScopedSourceProgramMarked(p){
        panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program generic children rewrite"})
    }
    if d,ok:=self.(*Domain);ok&&scopedSourceDomainMarked(d){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Domain generic children rewrite"})}
    if f,ok:=self.(*DomainFunc);ok&&ScopedSourceDomainFuncMarked(f){panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFunc generic children rewrite"})}
    if f,ok:=self.(*Function);ok&&f.sourcePIMixedFunction!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source PI mixed Function native mirror held"})}
    if f,ok:=self.(*Function);ok&&ScopedSourceLibraryFunctionMarked(f){panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Function generic children rewrite"})}
    if f,ok:=self.(*Function);ok&&sourceParsedFunctionSignatureMarked(f){panic(SourceAnnotationInfoUnavailable{Stage:"actual partial source Function rewrite"})}
    if f,ok:=self.(*Function);ok&&ScopedSourceGlobalFunctionMarked(f){panic(SourceAnnotationInfoUnavailable{Stage:"actual source global Function generic children rewrite"})}
    if m,ok:=self.(DecreasesClause);ok&&ScopedSourceDecreasesMarked(m){panic(SourceAnnotationInfoUnavailable{Stage:"actual source decreases generic children rewrite"})}
    if w,ok:=self.(*DecreasesWildcard);ok&&w.sourceGlobalWildcard!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source global wildcard generic children rewrite"})}
    if s,ok:=self.(*Seqn);ok&&s.sourceTerminationSeqn!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Seqn native rewrite held"})}
    if s,ok:=self.(*Seqn);ok&&sourceParsedSeqnMarked(s){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Seqn generic children rewrite"})}
    if s,ok:=self.(Stmt);ok&&sourceParsedHavocMarked(s){panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Havoc generic children rewrite"})}
    if w,ok:=self.(*While);ok&&sourceParsedWhileMarked(w){panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed While generic children rewrite"})}
    if l,ok:=self.(*Label);ok&&sourceParsedLabelMarked(l){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Label generic children rewrite"})}
    if f,ok:=self.(*ForPerm);ok&&sourceForPermMarked(f){panic(SourceAnnotationInfoUnavailable{Stage:"actual source ForPerm generic children rewrite"})}
    if s,ok:=self.(*Seqn);ok&&ScopedSourceOutlineGeneratedLowerMarked(s){
        panic(SourceAnnotationInfoUnavailable{Stage:"actual lower Outline generated Seqn generic children rewrite"})
    }
    if p,ok:=self.(*Predicate);ok&&sourceParsedPredicateMarked(p){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate generic children rewrite"})}
    if p,ok:=self.(*Predicate);ok&&ScopedSourcePredicateMarked(p){
        panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate generic children rewrite"})
    }
    if m,ok:=self.(*Method);ok&&m.sourceTerminationMethod!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Method native rewrite held"})}
    if m,ok:=self.(*Method);ok&&sourceParsedMethodMarked(m){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method generic children rewrite"})}
    if m,ok:=self.(*Method);ok&&ScopedSourceLibraryMethodMarked(m){panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Method generic children rewrite"})}
    if m,ok:=self.(*Method);ok&&ScopedSourceDefaultMethodMarked(m){
        panic(SourceAnnotationInfoUnavailable{Stage:"actual source default Method generic children rewrite"})
    }
    if app,ok:=self.(*PredicateAccess);ok&&sourcePredicateAccessListMarked(app){panic(SourceAnnotationInfoUnavailable{Stage:"actual source List PredicateAccess generic children rewrite"})}
    if app,ok:=self.(*FuncApp);ok&&ScopedSourceFuncAppListMarked(app){panic(SourceAnnotationInfoUnavailable{Stage:"actual source List FuncApp generic children rewrite"})}
    if app,ok:=self.(*DomainFuncApp);ok&&ScopedSourceDomainAppMarked(app){
        panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFuncApp generic children rewrite"})
    }
    if a,ok:=self.(AccessPredicate);ok&&ScopedSourceAccessPermissionMarked(a){
        panic(SourceAnnotationInfoUnavailable{Stage:"actual lower access permission Option generic children rewrite"})
    }
    if p,ok:=self.(*PredicateAccess);ok&&p.sourcePredicateArgs.lowerMarked{
        panic(SourceAnnotationInfoUnavailable{Stage:"actual lower PredicateAccess generic children rewrite"})
    }
    if t,ok:=self.(*Trigger);ok&&scopedSourceTriggerProductMarked(t){
        panic(SourceAnnotationInfoUnavailable{Stage:"actual source Trigger generic children rewrite"})
    }
    if q,ok:=self.(QuantifiedExp);ok&&scopedSourceLowerQuantifierMarked(q){
        panic(SourceAnnotationInfoUnavailable{Stage:"actual lower source quantifier generic children rewrite"})
    }
	if !forceRewrite && rt.Equal(self.Children(), children) && !pos.IsDefined() {
		return self
	}
	// Singleton objects shouldn't be rewritten, preserving their singularity
	if _, ok := self.(AtomicType); ok {
		return self
	}
	// Infer constructor from type
	constructorMirror := RewritableObj.primaryConstructors(self)

	// Add additional arguments to constructor call, besides children
	firstArgList := children
	var secondArgList []any
	switch x := self.(type) {
	// TODO (upstream): remove the following cases by implementing `HasExtraValList` on the respective classes
	case *DomainType:
		secondArgList = []any{x.TypeParameters()}
	case DomainAxiom:
		secondArgList = []any{x.Pos(), x.Info(), x.DomainName(), x.ErrT()}
	case *FuncApp:
		secondArgList = []any{x.Pos(), x.Info(), x.Typ(), x.ErrT()}
	case *DomainFunc:
		secondArgList = []any{x.Pos(), x.Info(), x.DomainName(), x.ErrT()}
	case *DomainFuncApp:
		secondArgList = []any{x.Pos(), x.Info(), x.Typ(), x.DomainName(), x.ErrT()}
	case *BackendFuncApp:
		secondArgList = []any{x.Pos(), x.Info(), x.Typ(), x.Interpretation(), x.ErrT()}
	case Node:
		secondArgList = x.GetMetadata()
	case HasExtraValList:
		secondArgList = rt.Map1(x.GetExtraVals(), func(ev any) any {
			// Replace positions with the new one
			_, isPosPair := ev.(rt.Tuple2[Position, Position])
			if pos.IsDefined() && isPosPair {
				return pos.Get()
			}
			return ev
		})
	}

	// Call constructor
	newNode := rt.TryCatch(func() any {
		return constructorMirror(rt.Concat(firstArgList, secondArgList))
	}, func(error) (any, bool) {
		if p, ok := self.(PNode); ok {
			panic(NewParseTreeDuplicationError(p, children))
		}
		return nil, false
	}, nil)

	// Copy member values, as they aren't in the parameters' list.
	if ev, ok := newNode.(HasExtraVars); ok {
		ev.CopyExtraVars(self)
	}

	return newNode.(Rewritable)
}

func (b *RewritableBase) Meta() rt.Tuple3[Position, Info, ErrorTrafo] {
	n, ok := b.Self().(Node)
	rt.Assert(ok, func() string { return "Only descendants of class 'Node' have metadata" })

	metadata := n.GetMetadata()
	return rt.T3(metadata[0].(Position), metadata[1].(Info), metadata[2].(ErrorTrafo))
}

func (b *RewritableBase) WithMeta(posInfoTrafo rt.Tuple3[Position, Info, ErrorTrafo]) Rewritable {
	self := b.Self().(Rewritable)
	_, isNode := self.(Node)
	rt.Assert(isNode, func() string { return "Only descendants of class 'Node' have metadata" })

	pos, info, trafo := posInfoTrafo.F1, posInfoTrafo.F2, posInfoTrafo.F3

	// Singleton objects shouldn't be rewritten, preserving their singularity
	if _, ok := self.(AtomicType); ok {
		return self
	}
	// Infer constructor from type
	constructorMirror := RewritableObj.primaryConstructors(self)

	var second []any
	switch d := self.(type) {
	case *FuncApp:
		second = []any{pos, info, d.Typ(), trafo}
	case *DomainFuncApp:
		second = []any{pos, info, d.Typ(), d.DomainName(), trafo}
	case *BackendFuncApp:
		second = []any{pos, info, d.Typ(), d.Interpretation(), trafo}
	case DomainMember:
		second = []any{pos, info, d.DomainName(), trafo}
	case *AdtDiscriminatorApp:
		second = []any{pos, info, d.AdtName(), trafo}
	case *AdtConstructor:
		second = []any{pos, info, d.Typ(), d.AdtName(), trafo}
	case *AdtConstructorApp:
		second = []any{pos, info, d.Typ(), d.AdtName(), trafo}
	case *AdtDestructorApp:
		second = []any{pos, info, d.Typ(), d.AdtName(), trafo}
	default:
		second = []any{pos, info, trafo}
	}

	// Actual selected pure Function metadata-only recreation retains
    // the original source owner; marked-invalid is technical refusal.
    if l,ok:=self.(*Let);ok&&l.sourceLet!=nil{result,k:=sourceSilverLetWithMeta(l,second);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Let metadata"})};return result}
    if e,ok:=self.(Exp);ok&&sourceDerivedCollectionMarked(e){v,k:=sourceDerivedCollectionWithMeta(e,second);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source derived collection metadata"})};return v}
    if app,ok:=self.(*BackendFuncApp);ok&&sourceBackendAppMarked(app){result,k:=sourceBackendAppWithMeta(app,second);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source BackendFuncApp metadata"})};return result}
    if e,ok:=self.(Exp);ok&&sourceExplicitCollectionMarked(e){result,known:=sourceExplicitCollectionWithMeta(e,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source explicit collection metadata"})};return result}
    if s,ok:=self.(*Seqn);ok&&s.sourceTerminationSeqn!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Seqn native rewrite held"})}
    if s,ok:=self.(*Seqn);ok&&sourceParsedSeqnMarked(s){result,known:=sourceParsedSeqnWithMeta(s,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Seqn metadata"})};return result}
    if s,ok:=self.(Stmt);ok&&sourceParsedHavocMarked(s){result,known:=sourceParsedHavocWithMeta(s,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed Havoc metadata"})};return result}
    if w,ok:=self.(*While);ok&&sourceParsedWhileMarked(w){result,known:=sourceParsedWhileWithMeta(w,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual parsed While metadata"})};return result}
    if l,ok:=self.(*Label);ok&&sourceParsedLabelMarked(l){result,known:=sourceParsedLabelWithMeta(l,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Label metadata"})};return result}
    if f,ok:=self.(*ForPerm);ok&&sourceForPermMarked(f){result,known:=sourceForPermWithMeta(f,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source ForPerm metadata"})};return result}
    if s,ok:=self.(*Seqn);ok&&ScopedSourceOutlineGeneratedLowerMarked(s){
        stmts,decls,known:=ScopedSourceOutlineGeneratedLowerFields(s)
        if !known||len(second)!=3{panic(SourceAnnotationInfoUnavailable{Stage:"actual lower Outline generated Seqn metadata"})}
        // Original primary constructor lookup and lazy children read
        // precede actual constructor. Known metadata-only same fields.
        children:=s.Children()
        if len(children)!=2{panic(SourceAnnotationInfoUnavailable{Stage:"actual lower Outline generated Seqn children"})}
        oldStmts,ok:=children[0].([]Stmt);if !ok||len(oldStmts)!=stmts.Len()||reflect.ValueOf(oldStmts).Pointer()!=reflect.ValueOf(s.ss).Pointer(){panic(SourceAnnotationInfoUnavailable{Stage:"actual lower Outline generated Seqn statements"})}
        for i,stmt:=range oldStmts{if stmt!=stmts.At(i){panic(SourceAnnotationInfoUnavailable{Stage:"actual lower Outline generated Seqn statements"})}}
        oldDecls,ok:=children[1].([]Declaration);if !ok||len(oldDecls)!=decls.Len()||reflect.ValueOf(oldDecls).Pointer()!=reflect.ValueOf(s.scopedSeqnDeclarations).Pointer(){panic(SourceAnnotationInfoUnavailable{Stage:"actual lower Outline generated Seqn declarations"})}
        for i,decl:=range oldDecls{if decl!=decls.At(i){panic(SourceAnnotationInfoUnavailable{Stage:"actual lower Outline generated Seqn declarations"})}}
        result,ok:=constructorMirror(rt.Concat(children,second)).(*Seqn)
        if !ok||result==nil||result.Self()!=result{panic(SourceAnnotationInfoUnavailable{Stage:"actual lower Outline generated Seqn constructor"})}
        result.sourceOutlineGeneratedLower=&scopedSourceOutlineGeneratedLower{self:result,stmts:stmts,decls:decls}
        if _,_,known:=ScopedSourceOutlineGeneratedLowerFields(result);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual lower Outline generated Seqn owner"})}
        return result
    }
    if p,ok:=self.(*Program);ok&&ScopedSourceProgramMarked(p){
        // The original constructor mirror was selected above. The actual
        // WithMeta route carries the retained unchanged first-list fields.
        result,known:=scopedSourceProgramWithMeta(p,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Program metadata reconstruction"})}
        return result
    }
    if d,ok:=self.(*Domain);ok&&scopedSourceDomainMarked(d){
        result,known:=scopedSourceDomainWithMeta(d,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Domain metadata reconstruction"})};return result
    }
    if f,ok:=self.(*DomainFunc);ok&&ScopedSourceDomainFuncMarked(f){
        result,known:=scopedSourceDomainFuncWithMeta(f,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFunc metadata reconstruction"})};return result
    }
    if f,ok:=self.(*Function);ok&&f.sourcePIMixedFunction!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"source PI mixed Function native mirror held"})}
    if f,ok:=self.(*Function);ok&&ScopedSourceLibraryFunctionMarked(f){result,known:=sourceLibraryFunctionWithMeta(f,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Function metadata reconstruction"})};return result}
    if f,ok:=self.(*Function);ok&&sourceParsedFunctionSignatureMarked(f){panic(SourceAnnotationInfoUnavailable{Stage:"actual partial source Function rewrite"})}
    if f,ok:=self.(*Function);ok&&ScopedSourceGlobalFunctionMarked(f){panic(SourceAnnotationInfoUnavailable{Stage:"actual source global Function metadata reconstruction"})}
    if m,ok:=self.(DecreasesClause);ok&&ScopedSourceDecreasesMarked(m){
        result,known:=sourceDecreasesMeasureWithMeta(m,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source decreases metadata reconstruction"})};return result
    }
    if w,ok:=self.(*DecreasesWildcard);ok&&w.sourceGlobalWildcard!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"actual source global wildcard metadata reconstruction"})}
    if p,ok:=self.(*Predicate);ok&&sourceParsedPredicateMarked(p){result,known:=sourceParsedPredicateWithMeta(p,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Predicate metadata"})};return result}
    if p,ok:=self.(*Predicate);ok&&ScopedSourcePredicateMarked(p){
        result,known:=scopedSourcePredicateWithMeta(p,constructorMirror,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Predicate metadata reconstruction"})}
        return result
    }
    if f,ok:=self.(*Function);ok&&ScopedSourcePureFunctionMarked(f){
        result,known:=scopedSourcePureFunctionWithMeta(f,constructorMirror,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Function metadata reconstruction"})}
        return result
    }
    if app,ok:=self.(*PredicateAccess);ok&&sourcePredicateAccessListMarked(app){result,known:=sourcePredicateAccessListWithMeta(app,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source List PredicateAccess metadata reconstruction"})};return result}
    if app,ok:=self.(*FuncApp);ok&&ScopedSourceFuncAppListMarked(app){result,known:=sourceFuncAppListWithMeta(app,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source List FuncApp metadata reconstruction"})};return result}
    if app,ok:=self.(*DomainFuncApp);ok&&scopedSourceDomainAppMapNMarked(app){
        result,known:=sourceDomainAppMapNWithMeta(app,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source MapN DomainFuncApp metadata reconstruction"})};return result
    }
    if app,ok:=self.(*DomainFuncApp);ok&&scopedSourceDomainAppVec1Marked(app){
        result,known:=sourceDomainAppVec1WithMeta(app,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Vector Map1 DomainFuncApp metadata reconstruction"})};return result
    }
    if app,ok:=self.(*DomainFuncApp);ok&&scopedSourceDomainAppList1Marked(app){
        result,known:=sourceDomainAppList1WithMeta(app,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source List DomainFuncApp metadata reconstruction"})};return result
    }
    if app,ok:=self.(*DomainFuncApp);ok&&ScopedSourceDomainAppMarked(app){
        result,known:=scopedSourceDomainAppWithMeta(app,constructorMirror,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source DomainFuncApp metadata reconstruction"})}
        return result
    }
    if a,ok:=self.(AccessPredicate);ok&&ScopedSourceAccessPermissionMarked(a){
        result,known:=sourceAccessOptionWithMeta(a,constructorMirror,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual lower access permission Option metadata reconstruction"})}
        return result
    }
    if p,ok:=self.(*PredicateAccess);ok&&p.sourcePredicateArgs.lowerMarked{
        result,known:=scopedSourceLowerPredicateAccessWithMeta(p,constructorMirror,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual lower PredicateAccess metadata reconstruction"})}
        return result
    }
    if t,ok:=self.(*Trigger);ok&&scopedSourceTriggerProductMarked(t){
        result,known:=scopedSourceTriggerProductWithMeta(t,constructorMirror,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Trigger metadata reconstruction"})}
        return result
    }
    if q,ok:=self.(QuantifiedExp);ok&&scopedSourceLowerQuantifierMarked(q){
        result,known:=scopedSourceQuantifiedMeta(q,constructorMirror,second)
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual lower source quantifier metadata reconstruction"})}
        return result
    }
    if m,ok:=self.(*Method);ok&&m.sourceTerminationMethod!=nil{panic(SourceAnnotationInfoUnavailable{Stage:"termination Method native rewrite held"})}
    if m,ok:=self.(*Method);ok&&sourceParsedMethodMarked(m){result,known:=sourceParsedMethodWithMeta(m,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source parsed Method metadata"})};return result}
    if m,ok:=self.(*Method);ok&&ScopedSourceLibraryMethodMarked(m){result,known:=sourceLibraryMethodWithMeta(m,second);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source library Method metadata"})};return result}
    if m,ok:=self.(*Method);ok&&ScopedSourceDefaultMethodMarked(m){
        // Only this actual WithMeta invocation carries the unchanged
        // source first-list occurrence. Generic WithChildren refuses.
        result,known:=scopedSourceDefaultMethodMirror(m,rt.Concat(self.Children(),second))
        if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source default Method metadata reconstruction"})}
        return result
    }
	// Call constructor
	return constructorMirror(rt.Concat(self.Children(), second)).(Rewritable)
}

func (*RewritableBase) InitProperties() {}

type ParseTreeDuplicationError struct {
	*rt.RuntimeException
	original    PNode
	newChildren []any
}

func NewParseTreeDuplicationError(original PNode, newChildren []any) *ParseTreeDuplicationError {
	return &ParseTreeDuplicationError{
		rt.NewRuntimeException(fmt.Sprintf("Cannot duplicate %s with new children %s", rt.Str(original), rt.Str(newChildren))),
		original, newChildren}
}
func (e *ParseTreeDuplicationError) Original() PNode        { return e.original }
func (e *ParseTreeDuplicationError) NewChildren() []any     { return e.newChildren }
func (*ParseTreeDuplicationError) ProductPrefix() string    { return "ParseTreeDuplicationError" }
func (e *ParseTreeDuplicationError) ProductElements() []any { return []any{e.original, e.newChildren} }
