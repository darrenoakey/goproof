// Source: property/TypeIdentity.scala and TypeMerging.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// MPL-2.0; Copyright (c) 2011-2020 ETH Zurich.
package implementation

import (
    "fmt"
    "strings"
    "gobra-direct/frontend/info/implementation/property"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/resolution"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/rt"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

// The supplier preserves each Scala interface-member map's key traversal
// and keeps the actual selected member object (including overload resolution).
type scopedInterfaceMembers = scalachamp.Map[resolution.MemberNameReference,st.TypeMember]
type scopedTypeIdentity struct {
    bounds util.TypeBounds
    underlying sourcebase.ScopedEval[st.Type,st.Type]
    interfaceMembers sourcebase.ScopedEval[*st.InterfaceT,scopedInterfaceMembers]
    member sourcebase.ScopedEval[st.TypeMember,st.Type]
    rawTypeEqual scopedBinaryTypes
}
func (t *scopedTypeIdentity) isUntyped(n st.Type) bool {
    i,ok:=n.(*st.IntT)
    return ok && util.EqualIntegerKinds(i.Kind(),t.bounds.UntypedConst)
}
func (t *scopedTypeIdentity) adtValueEqual(s *sourcebase.AttributeScope,l,r *st.AdtT) bool {
    if l==r { return true }
    if l.Context()!=r.Context() || !ast.ScopedAstCaseClassEqual(l.Decl(),r.Decl()) { return false }
    lc,rc:=l.Clauses(),r.Clauses()
    if len(lc)!=len(rc) { return false }
    for i,a:=range lc {
        b:=rc[i]
        if a==b { continue }
        if a.Name()!=b.Name() || a.Context()!=b.Context() ||
            !ast.ScopedAstCaseClassEqual(a.Decl(),b.Decl()) ||
            !ast.ScopedAstCaseClassEqual(a.TypeDecl(),b.TypeDecl()) { return false }
        af,bf:=a.Fields(),b.Fields()
        if len(af)!=len(bf) { return false }
        for j,f:=range af {
            if f.Name!=bf[j].Name || !t.rawTypeEqual(s,f.Type,bf[j].Type) { return false }
        }
    }
    return true
}
func (t *scopedTypeIdentity) IdenticalIn(s *sourcebase.AttributeScope,l,r st.Type) bool {
    return t.sourceIdenticalResultIn(s,l,r).Holds()
}

// Original identicalTypes is a flat Property, including recursive Boolean
// apply: a failed nested check computes its own label before yielding false.
func(t *scopedTypeIdentity)sourceIdenticalResultIn(s *sourcebase.AttributeScope,l,r st.Type)property.ScopedSourcePropertyResult{
    holds:=t.sourceIdenticalCheckIn(s,l,r)
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: %v is not identical to %v",l,r)},!holds)
}
func (t *scopedTypeIdentity) sourceIdenticalCheckIn(s *sourcebase.AttributeScope,l,r st.Type) bool {
    identical:=func(a,b st.Type) bool { return t.IdenticalIn(s,a,b) }
    lst,lok:=st.Single.Unapply(l)
    // Original nested tuple extractor does not demand right Single
    // if the left Single failed. Subsequent tuple patterns remain.
    var rst st.Type
    rok:=false
    if lok{rst,rok=st.Single.Unapply(r)}
    if !lok || !rok {
        if lv,ok:=l.(*st.InternalTupleT);ok{
            if rv,ok:=r.(*st.InternalTupleT);ok{
                lm,rm:=lv.ScopedSourceTupleVectorMarked(),rv.ScopedSourceTupleVectorMarked()
                if lm||rm{
                    if !lm||!rm{panic(scopedReceiverCollectionUnavailable{stage:"actual mixed tuple Type Vector identity"})}
                    left,lk:=lv.ScopedSourceTupleVector();right,rk:=rv.ScopedSourceTupleVector()
                    if !lk||!rk{panic(scopedReceiverCollectionUnavailable{stage:"actual tuple Type Vector identity owner"})}
                    equal,known:=left.ScopedSourceEqualSizeZipForall(right,identical)
                    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual tuple Type Vector zip"})}
                    return equal
                }
                return identicalAll(lv.Ts(),rv.Ts(),identical)
            }
            if r!=st.VoidType{return false}
            if lv.ScopedSourceTupleVectorMarked(){
                vec,known:=lv.ScopedSourceTupleVector()
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual tuple Type Vector void pattern"})}
                size,known:=vec.ScopedSourceSize()
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual tuple Type Vector size"})}
                return size==0
            }
            return len(lv.Ts())==0
        }
        if rv,ok:=r.(*st.InternalTupleT);ok{
            if l!=st.VoidType{return false}
            if rv.ScopedSourceTupleVectorMarked(){
                vec,known:=rv.ScopedSourceTupleVector()
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual tuple Type Vector void pattern"})}
                size,known:=vec.ScopedSourceSize()
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual tuple Type Vector size"})}
                return size==0
            }
            return len(rv.Ts())==0
        }
        return false
    }
    switch lst {
    case st.BooleanT,st.AssertionT,st.StringT,st.PermissionT,st.Float32T,st.Float64T,st.SortT,st.VoidType:
        return lst==rst
    }
switch l := lst.(type) {
	case *st.IntT:
		if y, ok := rst.(*st.IntT); ok {
			x, yk := l.Kind(), y.Kind()
			return scopedSourceIdenticalIntegerKinds(x,yk)
		}
																									case *st.DeclaredT:
		if r, ok := rst.(*st.DeclaredT); ok {
			return ast.ScopedAstCaseClassEqual(l.Decl(),r.Decl()) && l.Context() == r.Context()
		}
	case *st.ArrayT:
		if r, ok := rst.(*st.ArrayT); ok {
			return l.Length().Cmp(r.Length()) == 0 && identical(l.Elem(), r.Elem())
		}
	case *st.SliceT:
		if r, ok := rst.(*st.SliceT); ok {
			return identical(l.Elem(), r.Elem())
		}
	case *st.GhostSliceT:
		if r, ok := rst.(*st.GhostSliceT); ok {
			return identical(l.Elem(), r.Elem())
		}
	case *st.MapT:
                    if r,ok := rst.(*st.MapT); ok { return identical(l.Key(),r.Key()) && identical(l.Elem(),r.Elem()) }
                case *st.SequenceT:
                    if r,ok := rst.(*st.SequenceT); ok { return identical(l.Elem(),r.Elem()) }
                case *st.SetT:
		if r, ok := rst.(*st.SetT); ok {
			return identical(l.Elem(), r.Elem())
		}
	case *st.MultisetT:
		if r, ok := rst.(*st.MultisetT); ok {
			return identical(l.Elem(), r.Elem())
		}
	case *st.MathMapT:
		if r, ok := rst.(*st.MathMapT); ok {
			return identical(l.Key(), r.Key()) && identical(l.Elem(), r.Elem())
		}
	case *st.OptionT:
		if r, ok := rst.(*st.OptionT); ok {
			return identical(l.Elem(), r.Elem())
		}
	case *st.DomainT:
		r, ok := rst.(*st.DomainT)
		return ok && l.Context()==r.Context() && ast.ScopedAstCaseClassEqual(l.Decl(),r.Decl())
	case *st.AdtT:
		r, ok := rst.(*st.AdtT)
		return ok && t.adtValueEqual(s,l,r)
	case *st.StructT:
		if r, ok := rst.(*st.StructT); ok {
            // Actual extractor retains both source ListMaps. The
            // guarded selected path needs original size before zip.
            left,right:=l.Clauses(),r.Clauses()
            if left.ScopedSourceMarked()||right.ScopedSourceMarked(){
                if !left.ScopedSourceMarked()||!right.ScopedSourceMarked(){panic(scopedReceiverCollectionUnavailable{stage:"actual mixed struct ListMap source identity"})}
                if l.IsGhost()!=r.IsGhost()||l.Context()!=r.Context(){return false}
                ls,lk:=left.ScopedSourceSize()
                rs,rk:=right.ScopedSourceSize()
                if !lk||!rk{panic(scopedReceiverCollectionUnavailable{stage:"actual struct ListMap source size"})}
                if ls!=rs{return false}
                return scopedSourceStructClauseZipIdentity(left,right,identical)
            }
			if !(l.IsGhost() == r.IsGhost() && l.Context() == r.Context() && len(l.Clauses().Entries()) == len(r.Clauses().Entries())) {
				return false
			}
			le, re := l.Clauses().Entries(), r.Clauses().Entries()
			for i := range le {
				lc, rc := le[i].Clause, re[i].Clause
				_, lf := lc.(*st.StructFieldT)
				_, rf := rc.(*st.StructFieldT)
				_, lemb := lc.(*st.StructEmbeddedT)
				_, remb := rc.(*st.StructEmbeddedT)
				if !(le[i].Name == re[i].Name && lc.IsGhost() == rc.IsGhost() && identical(lc.Typ(), rc.Typ()) && ((lf && rf) || (lemb && remb))) {
					return false
				}
			}
			return true
		}
	case *st.InterfaceT:
		if r, ok := rst.(*st.InterfaceT); ok {
			lm := t.interfaceMembers(s,l)
                        rm := t.interfaceMembers(s,r)
                        // Scala lm.keySet.forall(k => rm.get(k).exists(m =>
                        // identicalTypes(memberType(m),memberType(lm(k))))).
                        // Do not reuse the key iterator's value in place of
                        // source lm(k), and evaluate the right memberType first.
                        matches:=func(left,right scopedInterfaceMembers)bool{
                            if !left.Valid()||!right.Valid(){panic(scopedReceiverCollectionUnavailable{stage:"interface type identity map"})}
                            return left.Each(func(entry scalachamp.MapEntry[resolution.MemberNameReference,st.TypeMember])bool{
                                other,found,known:=right.Get(entry.Key)
                                if !known{panic(scopedReceiverCollectionUnavailable{stage:"interface type identity right lookup"})}
                                if !found{return false}
                                otherType:=t.member(s,other)
                                member,present,known:=left.Get(entry.Key)
                                if !known||!present{panic(scopedReceiverCollectionUnavailable{stage:"interface type identity own lookup"})}
                                return identical(otherType,t.member(s,member))
                            })
                        }
                        return matches(lm,rm)&&matches(rm,lm)
		}
	case *st.ActualPointerT:
		if r, ok := rst.(*st.ActualPointerT); ok {
			return identical(l.Elem(), r.Elem())
		}
	case *st.GhostPointerT:
		if r, ok := rst.(*st.GhostPointerT); ok {
			return identical(l.Elem(), r.Elem())
		}
					case *st.FunctionT:
		if r, ok := rst.(*st.FunctionT); ok {
            lm,rm:=l.ScopedSourceFunctionVectorMarked(),r.ScopedSourceFunctionVectorMarked()
            if lm||rm{
                if !lm||!rm{panic(scopedReceiverCollectionUnavailable{stage:"actual mixed function Type Vector identity"})}
                left,lk:=l.ScopedSourceFunctionVector();right,rk:=r.ScopedSourceFunctionVector()
                if !lk||!rk{panic(scopedReceiverCollectionUnavailable{stage:"actual function Type Vector identity owner"})}
                equal,known:=left.ScopedSourceEqualSizeZipForall(right,identical)
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual function Type Vector zip"})}
                return equal&&identical(l.Result(),r.Result())
            }
			return len(l.Args()) == len(r.Args()) && identicalAll(l.Args(), r.Args(), identical) && identical(l.Result(), r.Result())
		}
	case *st.VariadicT:
		if r, ok := rst.(*st.VariadicT); ok {
			return identical(l.Elem(), r.Elem())
		}
	case *st.PredT:
		if r, ok := rst.(*st.PredT); ok {
            lm,rm:=l.ScopedSourcePredVectorMarked(),r.ScopedSourcePredVectorMarked()
            if lm||rm{
                if !lm||!rm{panic(scopedReceiverCollectionUnavailable{stage:"actual mixed PredT Type Vector identity"})}
                left,lk:=l.ScopedSourcePredVector();right,rk:=r.ScopedSourcePredVector()
                if !lk||!rk{panic(scopedReceiverCollectionUnavailable{stage:"actual PredT Type Vector identity owner"})}
                equal,known:=left.ScopedSourceEqualSizeZipForall(right,identical)
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual PredT Type Vector zip"})}
                return equal
            }
			return len(l.Args()) == len(r.Args()) && identicalAll(l.Args(), r.Args(), identical)
		}
	case *st.ChannelT:
		if r, ok := rst.(*st.ChannelT); ok {
			return identical(l.Elem(), r.Elem()) && l.Mod() == r.Mod()
		}
					}
    return false
}

func (t *scopedTypeIdentity) MergeIn(s *sourcebase.AttributeScope,l, r st.Type) (st.Type, bool) {
	lst, lok := st.Single.Unapply(l)
    var rst st.Type
    rok:=false
    if lok{rst,rok=st.Single.Unapply(r)}
	if lok && rok {
		identical := func(a, b st.Type) bool { return t.IdenticalIn(s,a,b) }
		under := func(x st.Type) st.Type { return t.underlying(s,x) }
		a, b := lst, rst
		switch {
		case identical(a, b):
			return a, true
		case identical(under(a), b):
			return a, true
		case identical(a, under(b)):
			return b, true
		}
		if t.isUntyped(b) && isIntT(under(a)) {
			return a, true
		}
		if t.isUntyped(a) && isIntT(under(b)) {
			return b, true
		}
		if t.isUntyped(b) && isFloatT(under(a)) {
			return a, true
		}
		if t.isUntyped(a) && isFloatT(under(b)) {
			return b, true
		}
		if b == st.UnboundedFloatT && isFloatT(under(a)) {
			return a, true
		}
		if a == st.UnboundedFloatT && isFloatT(under(b)) {
			return b, true
		}
        if (a==st.BooleanT && b==st.AssertionT) || (a==st.AssertionT && b==st.BooleanT) {
            return st.AssertionT,true
        }
		if isIntT(a) && st.IsPermissionT(b) {
			return st.PermissionT, true
		}
		if st.IsPermissionT(a) && isIntT(b) {
			return st.PermissionT, true
		}
		if ls, ok := a.(*st.SequenceT); ok {
			if rs, ok := b.(*st.SequenceT); ok {
				if m, ok := t.MergeIn(s,ls.Elem(), rs.Elem()); ok {
					return st.NewSequenceT(m), true
				}
				return nil, false
			}
		}
		if ls, ok := a.(*st.SetT); ok {
			if rs, ok := b.(*st.SetT); ok {
				if m, ok := t.MergeIn(s,ls.Elem(), rs.Elem()); ok {
					return st.NewSetT(m), true
				}
				return nil, false
			}
		}
		if ls, ok := a.(*st.MultisetT); ok {
			if rs, ok := b.(*st.MultisetT); ok {
				if m, ok := t.MergeIn(s,ls.Elem(), rs.Elem()); ok {
					return st.NewMultisetT(m), true
				}
				return nil, false
			}
		}
		if la, ok := a.(*st.ArrayT); ok {
			if ra, ok := b.(*st.ArrayT); ok && la.Length().Cmp(ra.Length()) == 0 {
				if m, ok := t.MergeIn(s,la.Elem(), ra.Elem()); ok {
					return st.NewArrayT(la.Length(), m), true
				}
				return nil, false
			}
		}
		if ls, ok := a.(*st.SliceT); ok {
			if rs, ok := b.(*st.SliceT); ok {
				if m, ok := t.MergeIn(s,ls.Elem(), rs.Elem()); ok {
					return st.NewSliceT(m), true
				}
				return nil, false
			}
		}
		if ls, ok := a.(*st.GhostSliceT); ok {
			if rs, ok := b.(*st.GhostSliceT); ok {
				if m, ok := t.MergeIn(s,ls.Elem(), rs.Elem()); ok {
					return st.NewGhostSliceT(m), true
				}
				return nil, false
			}
		}
		if lm, ok := a.(*st.MapT); ok {
			if rm, ok := b.(*st.MapT); ok {
				k, kok := t.MergeIn(s,lm.Key(), rm.Key())
                if !kok { return nil,false }
				v, vok := t.MergeIn(s,lm.Elem(), rm.Elem())
				if kok && vok {
					return st.NewMapT(k, v), true
				}
				return nil, false
			}
		}
		if lp, ok := a.(*st.ActualPointerT); ok {
			if rp, ok := b.(*st.ActualPointerT); ok {
				if m, ok := t.MergeIn(s,lp.Elem(), rp.Elem()); ok {
					return st.NewActualPointerT(m), true
				}
				return nil, false
			}
		}
		if lg, ok := a.(*st.GhostPointerT); ok {
			if rg, ok := b.(*st.GhostPointerT); ok {
				if m, ok := t.MergeIn(s,lg.Elem(), rg.Elem()); ok {
					return st.NewGhostPointerT(m), true
				}
				return nil, false
			}
		}
		if lc, ok := a.(*st.ChannelT); ok {
			if rc, ok := b.(*st.ChannelT); ok && lc.Mod() == rc.Mod() {
				if m, ok := t.MergeIn(s,lc.Elem(), rc.Elem()); ok {
					return st.NewChannelT(m, lc.Mod()), true
				}
				return nil, false
			}
		}
		return nil, false
	}
	if lv, ok := l.(*st.InternalTupleT); ok {
		if rv, ok := r.(*st.InternalTupleT); ok {
            lm,rm:=lv.ScopedSourceTupleVectorMarked(),rv.ScopedSourceTupleVectorMarked()
            if lm||rm{
                if !lm||!rm{panic(scopedReceiverCollectionUnavailable{stage:"actual mixed tuple Type Vector merge"})}
                left,lk:=lv.ScopedSourceTupleVector();right,rk:=rv.ScopedSourceTupleVector()
                if !lk||!rk{panic(scopedReceiverCollectionUnavailable{stage:"actual tuple Type Vector merge owner"})}
                merged,known:=left.ScopedSourceZipMerge(right,func(a,b st.Type)(st.Type,bool){return t.MergeIn(s,a,b)})
                if !known{return nil,false}
                return st.ScopedSourceNewInternalTupleT(merged),true
            }
            ls,rs:=lv.Ts(),rv.Ts()
            n:=len(ls)
            if len(rs)<n { n=len(rs) }
            // Actual v1.zip(v2) finishes the shorter pair Vector
            // before strict map of typeMerge. Retain Option outcomes,
            // then actual contains(None), then second map(_.get).
            // These temporary collections are not published identities.
            type pair struct{left,right st.Type}
            zipped:=make([]pair,n)
            for i:=range zipped{zipped[i]=pair{ls[i],rs[i]}}
            values:=make([]rt.Option[st.Type],n)
            for i,p:=range zipped{
                merged,known:=t.MergeIn(s,p.left,p.right)
                if known{values[i]=rt.Some[st.Type](merged)}else{values[i]=rt.None[st.Type]()}
            }
            for _,value:=range values{if value.IsEmpty(){return nil,false}}
            result:=make([]st.Type,len(values))
            for i,value:=range values{result[i]=value.Get()}
            return st.NewInternalTupleT(result),true
		}
	}
	return nil, false
}



// Original mergeableTypes / allMergeableTypes are flat Properties.
// Native Option/collection projection remains confined to the known prior
// merge algorithms; the Property result and label now retain source shape.
func(t *scopedTypeIdentity)sourceMergeableResultIn(s *sourcebase.AttributeScope,l,r st.Type)property.ScopedSourcePropertyResult{
    _,known:=t.MergeIn(s,l,r)
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: %v is not mergeable with %v",l,r)},!known)
}
func(t *scopedTypeIdentity)sourceAllMergeableResultIn(s *sourcebase.AttributeScope,types []st.Type)property.ScopedSourcePropertyResult{
    _,known:=scopedMergeAllIn(s,types,t.MergeIn)
    return property.ScopedSourceFailedProp(func()string{
        labels:=make([]string,len(types))
        for i,ty:=range types{labels[i]=ty.String()}
        return "property error: "+strings.Join(labels,",")+" are not mergeable"
    },!known)
}
