// Scala case-class value equality for frontend/base/Type.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
// This is not the Gobra identicalTypes language relation.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedTypeValues struct{}
func (v *scopedTypeValues) EqualIn(s *sourcebase.AttributeScope,a,b st.Type) bool {
	if a==nil||b==nil{return a==nil&&b==nil}
    ac,as,ak:=st.ScopedSourceArithmeticTypeClass(a)
    bc,bs,bk:=st.ScopedSourceArithmeticTypeClass(b)
    if !ak||!bk{panic(scopedReceiverCollectionUnavailable{stage:"actual Type case product class"})}
    if ac!=bc{return false}
    if !sourceRawTypeOwnerKnown(a)||!sourceRawTypeOwnerKnown(b){panic(scopedReceiverCollectionUnavailable{stage:"actual raw Type product owner"})}
    if a==b{return true}
    if as&&bs{return true}
	eq:=func(x,y st.Type) bool { return v.EqualIn(s,x,y) }
	switch x:=a.(type) {
	case nil:
		return false
	case *st.IntT:
		y:=b.(*st.IntT)
        left,lk:=util.ScalaIntegerKindValueName(x.Kind());right,rk:=util.ScalaIntegerKindValueName(y.Kind())
        if !lk||!rk{panic(scopedReceiverCollectionUnavailable{stage:"actual Type IntT IntegerKind product"})}
        return left==right
	case *st.ArrayT:
		y,ok:=b.(*st.ArrayT); return ok && x.Length().Cmp(y.Length())==0 && eq(x.Elem(),y.Elem())
	case *st.SliceT:
		y,ok:=b.(*st.SliceT); return ok && eq(x.Elem(),y.Elem())
	case *st.VariadicT:
		y,ok:=b.(*st.VariadicT); return ok && eq(x.Elem(),y.Elem())
	case *st.OptionT:
		y,ok:=b.(*st.OptionT); return ok && eq(x.Elem(),y.Elem())
	case *st.MapT:
		y,ok:=b.(*st.MapT); return ok && eq(x.Key(),y.Key()) && eq(x.Elem(),y.Elem())
	case *st.MathMapT:
		y,ok:=b.(*st.MathMapT); return ok && eq(x.Key(),y.Key()) && eq(x.Elem(),y.Elem())
	case *st.ActualPointerT:
		y,ok:=b.(*st.ActualPointerT); return ok && eq(x.Elem(),y.Elem())
	case *st.GhostPointerT:
		y,ok:=b.(*st.GhostPointerT); return ok && eq(x.Elem(),y.Elem())
	case *st.ChannelT:
		y,ok:=b.(*st.ChannelT); return ok && eq(x.Elem(),y.Elem()) && x.Mod()==y.Mod()
	case *st.GhostSliceT:
		y,ok:=b.(*st.GhostSliceT); return ok && eq(x.Elem(),y.Elem())
	case *st.SequenceT:
		y,ok:=b.(*st.SequenceT); return ok && eq(x.Elem(),y.Elem())
	case *st.SetT:
		y,ok:=b.(*st.SetT); return ok && eq(x.Elem(),y.Elem())
	case *st.MultisetT:
		y,ok:=b.(*st.MultisetT); return ok && eq(x.Elem(),y.Elem())
	case *st.FunctionT:
		y:=b.(*st.FunctionT)
        xm,ym:=x.ScopedSourceFunctionVectorMarked(),y.ScopedSourceFunctionVectorMarked()
        if xm||ym{
            if !xm||!ym{panic(scopedReceiverCollectionUnavailable{stage:"actual mixed FunctionT raw Type Vector equality"})}
            a,ak:=x.ScopedSourceFunctionVector();b,bk:=y.ScopedSourceFunctionVector()
            if !ak||!bk{panic(scopedReceiverCollectionUnavailable{stage:"actual FunctionT raw Type Vector owner"})}
            return sourceRawTypeVectorEqual(a,b,eq)&&eq(x.Result(),y.Result())
        }
        // Truly unmarked legacy projection remains unqualified.
        return identicalAll(x.Args(),y.Args(),eq)&&eq(x.Result(),y.Result())
	case *st.PredT:
		y:=b.(*st.PredT)
        xm,ym:=x.ScopedSourcePredVectorMarked(),y.ScopedSourcePredVectorMarked()
        if xm||ym{
            if !xm||!ym{panic(scopedReceiverCollectionUnavailable{stage:"actual mixed PredT raw Type Vector equality"})}
            a,ak:=x.ScopedSourcePredVector();b,bk:=y.ScopedSourcePredVector()
            if !ak||!bk{panic(scopedReceiverCollectionUnavailable{stage:"actual PredT raw Type Vector owner"})}
            return sourceRawTypeVectorEqual(a,b,eq)
        }
        return identicalAll(x.Args(),y.Args(),eq)
	case *st.InternalTupleT:
		y:=b.(*st.InternalTupleT)
        xm,ym:=x.ScopedSourceTupleVectorMarked(),y.ScopedSourceTupleVectorMarked()
        if xm||ym{
            if !xm||!ym{panic(scopedReceiverCollectionUnavailable{stage:"actual mixed InternalTupleT raw Type Vector equality"})}
            a,ak:=x.ScopedSourceTupleVector();b,bk:=y.ScopedSourceTupleVector()
            if !ak||!bk{panic(scopedReceiverCollectionUnavailable{stage:"actual InternalTupleT raw Type Vector owner"})}
            return sourceRawTypeVectorEqual(a,b,eq)
        }
        return identicalAll(x.Ts(),y.Ts(),eq)
	case *st.InternalSingleMulti:
		y,ok:=b.(*st.InternalSingleMulti); return ok && eq(x.Sin(),y.Sin()) && eq(x.Mul(),y.Mul())
	case *st.ImportT:
		y:=b.(*st.ImportT);return sourceRawTypeASTEqual(x.Decl(),y.Decl())
	case *st.DomainT:
		y:=b.(*st.DomainT);return sourceRawTypeASTEqual(x.Decl(),y.Decl())&&sourceRawTypeContextEqual(x.Context(),y.Context())
	case *st.DeclaredT:
		y:=b.(*st.DeclaredT);return sourceRawTypeASTEqual(x.Decl(),y.Decl())&&sourceRawTypeContextEqual(x.Context(),y.Context())
	case *st.InterfaceT:
		y:=b.(*st.InterfaceT);return sourceRawTypeASTEqual(x.Decl(),y.Decl())&&sourceRawTypeContextEqual(x.Context(),y.Context())
	case *st.StructT:
        y:=b.(*st.StructT)
        xm,ym:=x.ScopedSourceDerivedMarked(),y.ScopedSourceDerivedMarked()
        if xm||ym{
            if !xm||!ym{panic(scopedReceiverCollectionUnavailable{stage:"actual mixed StructT raw ListMap equality"})}
            // Scala generated equals tests primitive isGhost before the
            // reference products clauses, decl and context.
            if x.IsGhost()!=y.IsGhost(){return false}
            left,lk:=x.ScopedSourceStructClauses();right,rk:=y.ScopedSourceStructClauses()
            if !lk||!rk{panic(scopedReceiverCollectionUnavailable{stage:"actual StructT raw ListMap owner"})}
            equal,known:=left.ScopedSourceCaseEquals(right,func(a,b st.StructClauseT)bool{return sourceRawStructClauseEqual(a,b,eq)})
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual StructT raw ListMap product equality"})}
            return equal&&sourceRawTypeASTEqual(x.Decl(),y.Decl())&&sourceRawTypeContextEqual(x.Context(),y.Context())
        }
        // Truly unmarked legacy native map is explicitly unqualified.
        if x.IsGhost()!=y.IsGhost()||x.Context()!=y.Context()||!ast.ScopedAstCaseClassEqual(x.Decl(),y.Decl()){return false}
		ls,rs:=x.Clauses().Entries(),y.Clauses().Entries()
		if len(ls)!=len(rs) { return false }
		m:=make(map[string]st.StructClauseT,len(rs))
		for _,r:=range rs { m[r.Name]=r.Clause }
		for _,l:=range ls {
			r,found:=m[l.Name]
			if !found || l.Clause.IsGhost()!=r.IsGhost() { return false }
			_,lf:=l.Clause.(*st.StructFieldT)
			_,rf:=r.(*st.StructFieldT)
			if lf!=rf || !eq(l.Clause.Typ(),r.Typ()) { return false }
		}
		return true
	case *st.AdtClauseT:
        y:=b.(*st.AdtClauseT)
        xm,ym:=x.ScopedSourceFieldsMarked(),y.ScopedSourceFieldsMarked()
        if xm||ym{
            if !xm||!ym{panic(scopedReceiverCollectionUnavailable{stage:"actual mixed AdtClauseT raw fields Vector"})}
            if x.Name()!=y.Name(){return false}
            left,lk:=x.ScopedSourceAdtFieldsVector();right,rk:=y.ScopedSourceAdtFieldsVector()
            if !lk||!rk{panic(scopedReceiverCollectionUnavailable{stage:"actual AdtClauseT raw fields Vector owner"})}
            equal,known:=left.ScopedSourceCaseEquals(right,eq)
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual AdtClauseT raw fields Vector product"})}
            return equal&&sourceRawTypeASTEqual(x.Decl(),y.Decl())&&sourceRawTypeASTEqual(x.TypeDecl(),y.TypeDecl())&&sourceRawTypeContextEqual(x.Context(),y.Context())
        }
        // Truly unmarked native field projection remains unqualified.
        if x.Name()!=y.Name() || x.Context()!=y.Context() || !ast.ScopedAstCaseClassEqual(x.Decl(),y.Decl()) ||
			!ast.ScopedAstCaseClassEqual(x.TypeDecl(),y.TypeDecl()) { return false }
		ls,rs:=x.Fields(),y.Fields()
		if len(ls)!=len(rs) { return false }
		for j,l:=range ls { if l.Name!=rs[j].Name || !eq(l.Type,rs[j].Type) { return false } }
		return true
	case *st.AdtT:
        y:=b.(*st.AdtT)
        xm,ym:=x.ScopedSourceAdtClausesMarked(),y.ScopedSourceAdtClausesMarked()
        if xm||ym{
            if !xm||!ym{panic(scopedReceiverCollectionUnavailable{stage:"actual mixed AdtT raw clauses Vector"})}
            left,lk:=x.ScopedSourceAdtClausesVector();right,rk:=y.ScopedSourceAdtClausesVector()
            if !lk||!rk{panic(scopedReceiverCollectionUnavailable{stage:"actual AdtT raw clauses Vector owner"})}
            equal,known:=left.ScopedSourceCaseEquals(right,func(a,b *st.AdtClauseT)bool{return eq(a,b)})
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual AdtT raw clauses Vector product"})}
            return equal&&sourceRawTypeASTEqual(x.Decl(),y.Decl())&&sourceRawTypeContextEqual(x.Context(),y.Context())
        }
        if x.Context()!=y.Context()||!ast.ScopedAstCaseClassEqual(x.Decl(),y.Decl()){return false}
		ls,rs:=x.Clauses(),y.Clauses()
		if len(ls)!=len(rs) { return false }
		for j,l:=range ls { if !eq(l,rs[j]) { return false } }
		return true
	case *st.AbstractType:
		y,ok:=b.(*st.AbstractType)
		if !ok { return false }
		if equal,known:=x.SameScopedCallbackProduct(y); known { return equal }
		util.Violation("raw AbstractType equality requires certified scoped callback allocation provenance")
		return false
	default:
		// All remaining pinned types are case objects: only the same singleton
		// reference qualifies (already returned above).
		return false
	}
}



// Actual first-list source Vector.equals; same source Vector reference,
// size and ordered element law. Language identicalTypes is not used.
func sourceRawTypeVectorEqual(a,b st.ScopedSourceFrontendTypeVector,eq func(st.Type,st.Type)bool)bool{
    equal,known:=a.ScopedSourceCaseVectorEquals(b,eq)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual raw Type Vector product equality"})}
    return equal
}
func sourceRawTypeASTEqual(a,b ast.PNode)bool{
    equal,known:=ast.ScopedAstExactProductEqual(a,b)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual raw Type declaration product equality"})}
    return equal
}
func sourceRawTypeContextEqual(a,b st.ContextualTypeContext)bool{
    equal,known:=scalaReceiverOwnerIdentityEqual(a,b)
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual raw Type context reference equality"})}
    return equal
}


// Marked native container copies or invalidated projections are not actual
// source case-class occurrences, even at a same-reference equality shortcut.
func sourceRawTypeOwnerKnown(t st.Type)bool{
    switch x:=t.(type){
    case *st.IntT:
        _,known:=util.ScalaIntegerKindValueName(x.Kind())
        return known
    case *st.FunctionT:
        if x.ScopedSourceFunctionVectorMarked(){_,known:=x.ScopedSourceFunctionVector();return known}
    case *st.PredT:
        if x.ScopedSourcePredVectorMarked(){_,known:=x.ScopedSourcePredVector();return known}
    case *st.InternalTupleT:
        if x.ScopedSourceTupleVectorMarked(){_,known:=x.ScopedSourceTupleVector();return known}
    case *st.StructT:
        if x.ScopedSourceDerivedMarked(){_,known:=x.ScopedSourceStructClauses();return known}
    case *st.AdtT:
        if x.ScopedSourceAdtClausesMarked(){_,known:=x.ScopedSourceAdtClausesVector();return known}
    case *st.AdtClauseT:
        if x.ScopedSourceFieldsMarked(){_,known:=x.ScopedSourceAdtFieldsVector();return known}
    }
    return true
}


// Actual StructFieldT and StructEmbeddedT generated case equality:
// distinct case class discrimination, reference shortcut, primitive ghost
// then first-list Type product. The map calls this with right value first.
func sourceRawStructClauseEqual(a,b st.StructClauseT,eq func(st.Type,st.Type)bool)bool{
    switch a.(type){
    case *st.StructFieldT:if _,ok:=b.(*st.StructFieldT);!ok{return false}
    case *st.StructEmbeddedT:if _,ok:=b.(*st.StructEmbeddedT);!ok{return false}
    default:panic(scopedReceiverCollectionUnavailable{stage:"actual StructClauseT raw case product"})
    }
    if a==b{return true}
    return a.IsGhost()==b.IsGhost()&&eq(a.Typ(),b.Typ())
}
