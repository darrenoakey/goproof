// Source: property/Implements.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// MPL-2.0; Copyright (c) 2011-2020 ETH Zurich.
package implementation

import (
	"fmt"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/info/implementation/property"
	"gobra-direct/frontend/sourcebase"
)

type scopedImplements struct {
	underlying sourcebase.ScopedEval[st.Type,st.Type]
	memberSet sourcebase.ScopedEval[st.Type,scopedMethodSet]
	member sourcebase.ScopedEval[st.TypeMember,st.Type]
	identical scopedBinaryTypes
	rawTypeEqual scopedBinaryTypes
	demand func(*sourcebase.AttributeScope,st.Type,*st.InterfaceT)
}
func (i *scopedImplements) ApplyIn(s *sourcebase.AttributeScope,l,r st.Type) bool {
	return i.ResultIn(s,l,r).Holds()
}
func (i *scopedImplements) ResultIn(s *sourcebase.AttributeScope,l,r st.Type) property.PropertyResult {
	itf,ok:=i.underlying(s,r).(*st.InterfaceT)
	if !ok { return property.ErrorProp(nil) }
	result:=i.SyntaxIn(s,l,r)
	if result.Holds() && l!=st.NilType && !itf.IsEmpty() { i.demand(s,l,itf) }
	return result
}
func (i *scopedImplements) SyntaxIn(s *sourcebase.AttributeScope,l,r st.Type) property.PropertyResult {
	if _,ok:=i.underlying(s,r).(*st.InterfaceT); !ok {
		return property.FailedProp(func() string { return r.String()+" is not an interface" },true)
	}
	if l==st.NilType { return property.SuccessProp() }
	// PropertyResult.and evaluates both operands, including member reasons
	// when the supported-sort property is already false.
	supported:=i.identityPreserving(s,l,nil)
	success:=property.FailedProp(func() string { return "The type "+l.String()+" is not supported for interface" },!supported)
	required:=i.memberSet(s,r)
	provided:=i.memberSet(s,l)
	var reasons []string
	completed,known:=required.PrepareEachMember(func(name string,req st.TypeMember)bool{
		if _,pred:=req.(*st.MPredicateSpec); pred { return true }
		got,ok,known:=provided.PrepareLookup(name)
		if !known{panic(scopedReceiverCollectionUnavailable{stage:"implements provided lookup"})}
		if !ok {
			reasons=append(reasons,fmt.Sprintf("%s has no member with name %s",l,name))
		} else if !i.identical(s,i.member(s,req),i.member(s,got)) {
			reasons=append(reasons,"The member "+name+" has a different signature for implementation and interface")
		} else if got.Ghost()!=req.Ghost() {
			reasons=append(reasons,"For member "+name+", the 'ghost' declaration for implementation and interface does not match")
		} else {
			g,gm:=got.(st.Method)
			r,rm:=req.(st.Method)
			if gm && rm {
				if g.IsPure()!=r.IsPure() {
					reasons=append(reasons,"For member "+name+", the 'pure' annotation for implementation and interface does not match")
				} else if r.IsAtomic() && !g.IsAtomic() {
					reasons=append(reasons,"The implementation of atomic method "+name+" is not marked as atomic")
				}
			}
		}
		return true
	})
	if !known||!completed{panic(scopedReceiverCollectionUnavailable{stage:"implements required traversal"})}
	return success.And(property.FailedPropFromMessages(reasons))
}
func (i *scopedImplements) identityPreserving(s *sourcebase.AttributeScope,t st.Type,ancestors []st.Type) bool {
	for _,a:=range ancestors { if i.rawTypeEqual(s,a,t) { return true } }
	next:=append(append([]st.Type(nil),ancestors...),t)
	child:=func(x st.Type) bool { return i.identityPreserving(s,x,next) }
	x:=i.underlying(s,t)
	switch b:=x.(type) {
	case *st.IntT,st.PointerT,*st.SliceT,*st.MapT,*st.InterfaceT:
		return true
	case *st.StructT:
		for _,f:=range b.Clauses().Entries() { if f.Clause.IsGhost() || !child(f.Clause.Typ()) { return false } }
		return true
	case *st.ArrayT: return child(b.Elem())
	case *st.OptionT: return child(b.Elem())
	case *st.AdtT:
		for _,cl:=range b.Clauses() {
			for _,f:=range cl.Fields() { if !child(f.Type) { return false } }
		}
		return true
	case *st.DomainT:
		params:=[]ast.PParameter{}
		for _,f:=range b.Decl().Funcs.Values() {
			params=append(params,f.Args.Values()...)
			params=append(params,f.Result.Outs.Values()...)
		}
		types:=make([]st.Type,len(params))
		for j,p:=range params {
			types[j]=b.Context().(scopedIdContext).MiscTypeIn(s,p)
		}
		children:=make([]st.Type,0,len(types))
		for _,ty:=range types { if !i.rawTypeEqual(s,ty,b) { children=append(children,ty) } }
		for _,ty:=range children { if !child(ty) { return false } }
		return true
	case st.GhostCollectionType: return child(b.Elem())
	}
	return x==st.NilType || x==st.BooleanT || x==st.StringT
}
