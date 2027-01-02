// Source: resolution/MemberResolution.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06 (MPL-2.0; Copyright (c) 2011-2020 ETH Zurich).
package implementation

import (
	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedLookup[M any] struct {
	member M
	path []resolution.MemberPath
	present bool
    source ast.SourceAstOption[*resolution.SourceMemberPathPair]
    sourceKnown bool
}

// Native fields are the existing immediate projections. The source
// Option/Tuple2 remains the exact object returned by lookupWithPath,
// available to the original covariance/orElse consumers without rebuilding.
func scopedRetainMemberLookup[M st.TypeMember](o ast.SourceAstOption[*resolution.SourceMemberPathPair]) scopedLookup[M] {
    if o.IsEmpty(){return scopedLookup[M]{source:o,sourceKnown:true}}
    p:=o.Get()
    member,ok:=p.Member().(M);if !ok{panic(scopedReceiverCollectionUnavailable{stage:"source member lookup projection"})}
    return scopedLookup[M]{member:member,path:p.PathValues(),present:true,source:o,sourceKnown:true}
}
type scopedMemberReceiver interface {
	TryAddressableMethodLikeLookupIn(*sourcebase.AttributeScope, st.Type, *ast.PIdnUse) scopedLookup[st.TypeMember]
	TryNonAddressableMethodLikeLookupIn(*sourcebase.AttributeScope, st.Type, *ast.PIdnUse) scopedLookup[st.TypeMember]
}

type scopedMemberLookup struct {
	field func(*sourcebase.AttributeScope, st.Type, *ast.PIdnUse) scopedLookup[st.StructMember]
	adtField func(*sourcebase.AttributeScope, st.Type, *ast.PIdnUse) scopedLookup[st.AdtMember]
	wellDefExpr sourcebase.ScopedEval[ast.PExpression,bool]
	localContext st.ContextualTypeContext
	localReceiver scopedMemberReceiver
	goEffAddressable sourcebase.ScopedEval[ast.PExpression,bool]
	effAddressable sourcebase.ScopedEval[ast.PExpression,bool]
	adtConstructor *sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[*st.AdtClause]]
	preparedDomainNameDomain *resolution.PreparedMemberNameDomain[*st.DomainFunction]
	domainFunction *sourcebase.ScopedCachedAttribute[st.Type,*resolution.PreparedAdvancedMemberSet[*st.DomainFunction]]
	imports *scopedImportEnvironment
	ambiguity *scopedAmbiguity
	symb sourcebase.ScopedEval[ast.PType, st.Type]
	expr sourcebase.ScopedEval[ast.PExpression, st.Type]
}

func (m *scopedMemberLookup) receiverContext(t st.Type) scopedMemberReceiver {
	for {
		single, ok := st.Single.Unapply(t)
		if !ok { return m.localReceiver }
		switch x := single.(type) {
		case st.ContextualType:
			if x.Context()==m.localContext { return m.localReceiver }
			return x.Context().(scopedMemberReceiver)
		case st.PointerT:
			t = x.Elem()
		default:
			return m.localReceiver
		}
	}
}

type scopedSourceMethodLikePair struct{
    addressable ast.SourceAstOption[*resolution.SourceMemberPathPair]
    nonAddressable ast.SourceAstOption[*resolution.SourceMemberPathPair]
}
func scopedActualMemberLookup[M any](r scopedLookup[M])ast.SourceAstOption[*resolution.SourceMemberPathPair]{
    if !r.sourceKnown{panic(scopedReceiverCollectionUnavailable{stage:"actual MemberResolution source lookup"})}
    return r.source
}
func (m *scopedMemberLookup) methodLikeExprIn(s *sourcebase.AttributeScope,e ast.PExpression,id *ast.PIdnUse)*scopedSourceMethodLikePair{
    if m.wellDefExpr(s,e){
        typ:=m.expr(s,e)
        ctx:=m.receiverContext(typ)
        a:=scopedActualMemberLookup(ctx.TryAddressableMethodLikeLookupIn(s,typ,id))
        n:=scopedActualMemberLookup(ctx.TryNonAddressableMethodLikeLookupIn(s,typ,id))
        return &scopedSourceMethodLikePair{addressable:a,nonAddressable:n}
    }
    return &scopedSourceMethodLikePair{
        addressable:ast.NewSourceAstNone[*resolution.SourceMemberPathPair](),
        nonAddressable:ast.NewSourceAstNone[*resolution.SourceMemberPathPair](),
    }
}

func scopedDotSourceError(id *ast.PIdnUse,msg string)ast.SourceAstOption[*resolution.SourceMemberPathPair]{
    return resolution.SourceDotErrorPair(st.NewErrorMsgEntity(sourceGhostError(id,msg,true).values()))
}

func (m *scopedMemberLookup) TryDotLookupSourceIn(s *sourcebase.AttributeScope,b ast.PExpressionOrType,id *ast.PIdnUse)ast.SourceAstOption[*resolution.SourceMemberPathPair]{
    switch base:=m.ambiguity.exprOrTypeSourceIn(s,b).(type){
    case *scopedSourceExprLeft:
        e:=base.value
        pair:=m.methodLikeExprIn(s,e,id)
        addr,non:=pair.addressable,pair.nonAddressable
        if addr.IsEmpty()&&non.IsEmpty(){
            typ:=m.expr(s,e)
            field:=scopedActualMemberLookup(m.field(s,typ,id))
            if !field.IsEmpty(){return field}
            return scopedActualMemberLookup(m.adtField(s,typ,id))
        }
        // Original lazy val isEffAddressable is first demanded here and
        // once. isGoEffAddressable is only demanded after both first tests.
        effective:=m.effAddressable(s,e)
        switch {
        case effective&&!addr.IsEmpty():return addr
        case !effective&&!non.IsEmpty():return non
        case m.goEffAddressable(s,e)&&!addr.IsEmpty()&&non.IsEmpty():
            return scopedDotSourceError(id,id.String()+" requires a shared receiver ('share' or '@' annotations might be missing).")
        case !effective&&!addr.IsEmpty():
            return scopedDotSourceError(id,id.String()+" requires the receiver to be effectively addressable, but got "+e.String()+" instead")
        case effective&&addr.IsEmpty()&&!non.IsEmpty():
            return scopedDotSourceError(id,id.String()+" expects a non-effectively addressable receiver, but got "+e.String()+" instead")
        default:
            util.Violation("unexpected case reached: "+e.String())
            return ast.NewSourceAstNone[*resolution.SourceMemberPathPair]()
        }
    case *scopedSourceExprRight:
        typ:=m.symb(s,base.value)
        switch t:=typ.(type){
        case *st.ImportT:
            return scopedActualMemberLookup(m.imports.PackageLookupIn(s,frontend.RegularImport{ImportPath:t.Decl().ImportPath()},id))
        case *st.DeclaredT:
            if d,ok:=t.Decl().(*ast.PTypeDef);ok{
                switch rhs:=d.Right.(type){
                case *ast.PAdtType:
                    typ:=t.Context().(scopedSymbolContext).SymbTypeIn(s,rhs)
                    o,known:=m.adtConstructor.ApplyIn(s,typ).PrepareLookupWithSourcePath(id.Name)
                    if !known{panic(scopedReceiverCollectionUnavailable{stage:"ADT constructor lookup"})}
                    return o
                case *ast.PDomainType:
                    typ:=t.Context().(scopedSymbolContext).SymbTypeIn(s,rhs)
                    o,known:=m.domainFunction.ApplyIn(s,typ).PrepareLookupWithSourcePath(id.Name)
                    if !known{panic(scopedReceiverCollectionUnavailable{stage:"domain function lookup"})}
                    return o
                }
            }
        }
        return scopedActualMemberLookup(m.receiverContext(typ).TryNonAddressableMethodLikeLookupIn(s,typ,id))
    default:panic(scopedReceiverCollectionUnavailable{stage:"actual MemberResolution source Either"})
    }
}

func (m *scopedMemberLookup) TryDotLookupIn(s *sourcebase.AttributeScope,b ast.PExpressionOrType,id *ast.PIdnUse)(st.Entity,[]resolution.MemberPath,bool){
    o:=m.TryDotLookupSourceIn(s,b,id)
    if o.IsEmpty(){return nil,nil,false}
    p:=o.Get()
    return p.Member(),p.PathValues(),true
}
