// Source: resolution/MemberResolution.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	"fmt"
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/resolution"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
)

type scopedMethodSet = *resolution.PreparedAdvancedMemberSet[st.TypeMember]
type scopedInterfaceMethodContext interface {
	LocalInterfaceMethodSetIn(*sourcebase.AttributeScope,*st.InterfaceT) scopedMethodSet
}
type scopedLocalMemberSetContext interface {
	LocalMemberSetIn(*sourcebase.AttributeScope,st.Type) scopedMethodSet
}

type scopedMethodSets struct {
	local st.ContextualTypeContext
	preparedNameDomain *resolution.PreparedMemberNameDomain[st.TypeMember]
	def sourcebase.ScopedEval[*ast.PIdnDef,st.Entity]
	entity sourcebase.ScopedEval[ast.PIdnNode,st.Entity]
	receiver sourcebase.ScopedEval[st.Type,scopedMethodSet]
	itf *sourcebase.ScopedCachedAttribute[*st.InterfaceT,scopedMethodSet]
	promotionSuffix *sourcebase.ScopedCachedAttribute[st.Type,scopedMethodSet]
	addressable *sourcebase.ScopedCachedAttribute[st.Type,scopedMethodSet]
	nonAddressable *sourcebase.ScopedCachedAttribute[st.Type,scopedMethodSet]
}

func newScopedMethodSets(m *scopedMethodSets) *scopedMethodSets {
	m.itf=&sourcebase.ScopedCachedAttribute[*st.InterfaceT,scopedMethodSet]{
		Name:"interfaceMethodSetAttr",Node:func(t *st.InterfaceT) *sourcebase.AttributeNode { return t.AttributeNode() },
		Compute:m.interfaceSetIn,
	}
	node:=func(t st.Type) *sourcebase.AttributeNode { return t.AttributeNode() }
	m.promotionSuffix=&sourcebase.ScopedCachedAttribute[st.Type,scopedMethodSet]{
		Name:"pastPromotionsMethodSuffix",Node:node,Compute:m.computePromotionSuffixIn,
	}
	promoted:=m.newPastPreparedPromotions(node)
	makeAttribute:=func(name string,addr bool) *sourcebase.ScopedCachedAttribute[st.Type,scopedMethodSet] {
		return &sourcebase.ScopedCachedAttribute[st.Type,scopedMethodSet]{
			Name:name,Node:node,Compute:func(s *sourcebase.AttributeScope,t st.Type) scopedMethodSet {
				x,ok:=st.Single.Unapply(t)
				if !ok { return m.emptyPreparedMethodSet() }
				past:=promoted.ApplyIn(s,false,x)
				return requirePreparedMethodSet(prepareReceiverMemberUnion(past,m.receiverSuffixIn(s,x,addr)))
			},
		}
	}
	m.addressable=makeAttribute("addressableMethodSet",true)
	m.nonAddressable=makeAttribute("nonAddressableMethodSet",false)
	return m
}
// Unknown source products/collection laws are technical failures, never
// an apparently successful empty set or a lookup miss.
func requirePreparedMethodSet(set scopedMethodSet,known bool) scopedMethodSet {
    if !known||set==nil{panic(scopedReceiverCollectionUnavailable{stage:"prepared method/interface set"})}
    return set
}
func (m *scopedMethodSets) emptyPreparedMethodSet() scopedMethodSet {
    return requirePreparedMethodSet(resolution.PrepareEmptyAdvancedMemberSet(m.preparedNameDomain))
}
func (m *scopedMethodSets) unionPreparedMethodVector(sets []scopedMethodSet) scopedMethodSet {
    if len(sets)==0{return m.emptyPreparedMethodSet()}
    result:=sets[0]
    for _,set:=range sets[1:]{result=requirePreparedMethodSet(prepareReceiverMemberUnion(result,set))}
    return result
}

func (m *scopedMethodSets) receiverSuffixIn(s *sourcebase.AttributeScope,t st.Type,addr bool) scopedMethodSet {
    direct:=m.receiver(s,t)
    if p,ok:=t.(st.PointerT);ok{
        indirect:=requirePreparedMethodSet(m.receiver(s,p.Elem()).PrepareRef())
        return requirePreparedMethodSet(prepareReceiverMemberUnion(direct,indirect))
    }
    if addr{
        indirect:=requirePreparedMethodSet(m.receiver(s,st.NewActualPointerT(t)).PrepareDeref())
        return requirePreparedMethodSet(prepareReceiverMemberUnion(direct,indirect))
    }
    return direct
}
func (m *scopedMethodSets) computePromotionSuffixIn(s *sourcebase.AttributeScope,t st.Type) scopedMethodSet {
    if itf,ok:=t.(*st.InterfaceT);ok{return m.InterfaceMethodSetIn(s,itf)}
    return m.receiverSuffixIn(s,t,true)
}
func (m *scopedMethodSets) promotionSuffixIn(s *sourcebase.AttributeScope,t st.Type) scopedMethodSet {
    return m.promotionSuffix.ApplyIn(s,t)
}

// Actual makePastPromotions(pastPromotionsMethodSuffix), with one memoized
// parameter attribute and original declared/pointer/struct/interface order.
// Other prepared member families must still migrate their own continuations.
func (m *scopedMethodSets) newPastPreparedPromotions(node func(st.Type)*sourcebase.AttributeNode) *sourcebase.ScopedParamAttribute[bool,st.Type,scopedMethodSet,bool] {
    promoted:=&sourcebase.ScopedParamAttribute[bool,st.Type,scopedMethodSet,bool]{
        Name:"pastPromotedMethods",Node:node,Normalize:func(b bool)bool{return b},
    }
    promoted.Compute=func(s *sourcebase.AttributeScope,pastDeref bool,t st.Type) scopedMethodSet{
        switch x:=t.(type){
        case *st.DeclaredT:
            ctx:=x.Context().(scopedSymbolContext)
            return requirePreparedMethodSet(promoted.ApplyIn(s,pastDeref,ctx.SymbTypeIn(s,typeDeclRHS(x.Decl()))).PrepareSurface())
        case st.PointerT:
            if !pastDeref{return requirePreparedMethodSet(promoted.ApplyIn(s,true,x.Elem()).PrepareRef())}
        case *st.StructT:
            items:=x.Decl().Embedded().Values()
            sets:=make([]scopedMethodSet,0,len(items))
            for _,e:=range items{
                ctx:=x.Context().(scopedEmbeddedContext)
                et:=ctx.MiscTypeIn(s,e.Typ)
                direct:=m.promotionSuffixIn(s,et)
                all:=requirePreparedMethodSet(prepareReceiverMemberUnion(direct,promoted.ApplyIn(s,false,et)))
                field:=ctx.CreateEmbbedIn(s,e)
                sets=append(sets,requirePreparedMethodSet(all.PreparePromote(field,func(e *st.Embbed)bool{_,ok:=scalaStructMemberDescribe(e);return ok})))
            }
            return m.unionPreparedMethodVector(sets)
        case *st.InterfaceT:
            if !pastDeref{return m.promotionSuffixIn(s,x)}
        }
        return m.emptyPreparedMethodSet()
    }
    return promoted
}
func (m *scopedMethodSets) LocalMemberSetIn(s *sourcebase.AttributeScope,t st.Type) scopedMethodSet {
	return m.nonAddressable.ApplyIn(s,t)
}
func (m *scopedMethodSets) TryAddressableMethodLikeLookupIn(s *sourcebase.AttributeScope,t st.Type,id *ast.PIdnUse) scopedLookup[st.TypeMember] {
	o,known:=m.addressable.ApplyIn(s,t).PrepareLookupWithSourcePath(id.Name)
	if !known{panic(scopedReceiverCollectionUnavailable{stage:"addressable method lookup"})}
	return scopedRetainMemberLookup[st.TypeMember](o)
}
func (m *scopedMethodSets) TryNonAddressableMethodLikeLookupIn(s *sourcebase.AttributeScope,t st.Type,id *ast.PIdnUse) scopedLookup[st.TypeMember] {
	o,known:=m.nonAddressable.ApplyIn(s,t).PrepareLookupWithSourcePath(id.Name)
	if !known{panic(scopedReceiverCollectionUnavailable{stage:"non-addressable method lookup"})}
	return scopedRetainMemberLookup[st.TypeMember](o)
}
func (m *scopedMethodSets) MemberSetIn(s *sourcebase.AttributeScope,t st.Type) scopedMethodSet {
	if context,ok:=scopedReceiverOwningContext(t); ok && context!=m.local {
		return context.(scopedLocalMemberSetContext).LocalMemberSetIn(s,t)
	}
	return m.LocalMemberSetIn(s,t)
}
// Whereas assignability's initialization check first peels pointers, the
// method context checks Single and contextual ownership at every step.
func scopedReceiverOwningContext(t st.Type) (st.ContextualTypeContext,bool) {
	for {
		x,ok:=st.Single.Unapply(t)
		if !ok { return nil,false }
		switch y:=x.(type) {
		case st.ContextualType: return y.Context(),true
		case st.PointerT: t=y.Elem()
		default: return nil,false
		}
	}
}
func (m *scopedMethodSets) LocalInterfaceMethodSetIn(s *sourcebase.AttributeScope,t *st.InterfaceT) scopedMethodSet {
	if t.Context()!=m.local { util.Violation(fmt.Sprintf("interface %v does not belong to this context",t.Decl())) }
	return m.itf.ApplyIn(s,t)
}
func (m *scopedMethodSets) InterfaceMethodSetIn(s *sourcebase.AttributeScope,t *st.InterfaceT) scopedMethodSet {
	if t.Context()==m.local { return m.LocalInterfaceMethodSetIn(s,t) }
	return t.Context().(scopedInterfaceMethodContext).LocalInterfaceMethodSetIn(s,t)
}
func (m *scopedMethodSets) InterfaceMembersIn(s *sourcebase.AttributeScope,t *st.InterfaceT) scopedInterfaceMembers {
	set:=m.InterfaceMethodSetIn(s,t)
	result,known:=set.PrepareToMap(preparedMethodMemberSame)
	if !known{panic(scopedReceiverCollectionUnavailable{stage:"interface toMap"})}
	return result
}
func (m *scopedMethodSets) interfaceSetIn(s *sourcebase.AttributeScope,t *st.InterfaceT) scopedMethodSet {
	decl:=t.Decl()
	meth:=make([]st.TypeMember,0,decl.MethSpecs.Len())
	for _,n:=range decl.MethSpecs.Values() { meth=append(meth,rt.As[*st.MethodSpec](m.def(s,n.Id))) }
	mset:=requirePreparedMethodSet(prepareMethodMemberSet(m.preparedNameDomain,meth))
	pred:=make([]st.TypeMember,0,decl.PredSpecs.Len())
	for _,n:=range decl.PredSpecs.Values() { pred=append(pred,rt.As[*st.MPredicateSpec](m.def(s,n.Id))) }
	pset:=requirePreparedMethodSet(prepareMethodMemberSet(m.preparedNameDomain,pred))
	sets:=[]scopedMethodSet{requirePreparedMethodSet(prepareReceiverMemberUnion(mset,pset))}
	for _,e:=range decl.Embedded.Values() {
		var id *ast.PIdnUse
		switch n:=e.Typ.(type) {
		case *ast.PNamedOperand: id=n.Id
		case *ast.PDot: id=n.Id
		default: util.Violation(fmt.Sprintf("expected named interface, got %v",e.Typ))
		}
		entity:=m.entity(s,id)
		named,ok:=entity.(*st.NamedType);if !ok{panic(rt.NewMatchError(entity))}
		td,ok:=named.Decl.(*ast.PTypeDef);if !ok{panic(rt.NewMatchError(entity))}
		rhs,ok:=td.Right.(*ast.PInterfaceType);if !ok{panic(rt.NewMatchError(entity))}
		actual:=named.Context().(scopedSymbolContext).SymbTypeIn(s,rhs)
		embedded,ok:=actual.(*st.InterfaceT)
		if !ok { util.Violation(fmt.Sprintf("expected interface type, but got %v",actual)) }
		sets=append(sets,requirePreparedMethodSet(m.InterfaceMethodSetIn(s,embedded).PreparePromoteItf(e.Typ.GetName())))
	}
	return m.unionPreparedMethodVector(sets)
}
