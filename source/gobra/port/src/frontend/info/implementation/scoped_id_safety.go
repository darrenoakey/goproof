// Source: typing/IdTyping.scala and typing/ghost/GhostIdTyping.scala
// at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
	"gobra-direct/util"
)

type scopedIdSafety struct {
	local st.ContextualTypeContext
	child scopedNodeRelation
	entity sourcebase.ScopedEval[ast.PIdnNode,st.Entity]
	isDef sourcebase.ScopedEval[*ast.PIdnUnk,bool]
	typeSwitch func(*sourcebase.AttributeScope,ast.PIdnNode) (ast.PType,bool)
	andType ScopedWellDefinedness[ast.PType]
	andExpr ScopedWellDefinedness[ast.PExpression]
	miscDef sourcebase.ScopedEval[ast.PMisc,bool]
	miscType sourcebase.ScopedEval[ast.PMisc,st.Type]
	exprType sourcebase.ScopedEval[ast.PExpression,st.Type]
}
func scopedValidity(ok bool) ValidityMessages {
	if !ok { return unsafeForwardMessage }
	return LocalMessages{Messages:sourcebase.NoMessages()}
}
func (t *scopedIdSafety) checkIn(s *sourcebase.AttributeScope,id ast.PIdnNode) ValidityMessages {
	e:=t.entity(s,id)
	switch x:=e.(type) {
	case *st.UnknownEntity: return LocalMessages{Messages:sourceGhostError(id,"got unknown identifier "+id.String(),true).values()}
	case *st.MultipleEntity: return LocalMessages{Messages:sourceGhostError(id,"got duplicate identifier "+id.String(),true).values()}
	case *st.ErrorMsgEntity: return LocalMessages{Messages:x.Messages()}
	}
	if regular,ok:=e.(st.Regular); ok && regular.Context()!=t.local { return scopedValidity(true) }
	var m ValidityMessages
	switch x:=e.(type) {
	case st.BuiltInEntity:
		return scopedValidity(true)
	case st.ActualRegular:
		m=t.actualIn(s,id,x)
	case st.GhostRegular:
		m=t.ghostIn(s,x)
	default:
		util.Violation("unexpected entity in wellDefID: "+id.String())
		return nil
	}
	// This is an unsafe-forward result (invalid with no output), not a
	// synthetic diagnostic. Foreign/error/builtin cases never hit this filter.
	switch n:=id.(type) {
	case ast.PUseLikeId: return scopedValidity(m.Valid())
	case *ast.PIdnUnk:
		if !t.isDef(s,n) { return scopedValidity(m.Valid()) }
	}
	return m
}
// Actual selected BaseTyping.LocalMessages instance retains the source
// Message Vector; validity reads isEmpty, only the external Out API projects.
type scopedSourceCyclicMessages struct{
    validityMessagesMarker
    out sourceGhostMessagesVector
}
func(m *scopedSourceCyclicMessages)Valid()bool{return m.out.len()==0}
func(m *scopedSourceCyclicMessages)Out()[]sourcebase.Message{return m.out.values()}

// IdTyping.isNotCyclic evaluates the diagnostic label before the match.
// Every recursive invocation constructs its own LocalMessages; only valid
// is demanded by the parent. The exact immutable Entity Set is inherited.
func(t *scopedIdSafety)sourceIsNotCyclicIn(s *sourcebase.AttributeScope,n ast.PNode,seen scalachamp.Set[st.Entity])*scopedSourceCyclicMessages{
    label:="got cyclic structure starting at "+n.String()
    invalid:=false
    if id,ok:=n.(ast.PIdnNode);ok{
        entity:=t.entity(s,id)
        found,known:=seen.Contains(entity)
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"source cyclic Entity Set.contains"})}
        if found{
            invalid=true
        }else if c,ok:=entity.(*st.SingleConstant);ok{
            if !scopedSourceConstantBound(c){panic(scopedReceiverCollectionUnavailable{stage:"source cyclic SingleConstant constructor"})}
            same,known:=scalaReceiverOwnerIdentityEqual(c.Context(),t.local)
            if !known{panic(scopedReceiverCollectionUnavailable{stage:"source cyclic constant context identity"})}
            if same{
                next,known:=seen.Add(c)
                if !known{panic(scopedReceiverCollectionUnavailable{stage:"source cyclic Entity Set.incl"})}
                invalid=!t.sourceIsNotCyclicIn(s,c.Exp,next).Valid()
            }
        }
    }else{
        for _,child:=range t.child.Apply(n){
            if !t.sourceIsNotCyclicIn(s,child,seen).Valid(){
                invalid=true
                break
            }
        }
    }
    return &scopedSourceCyclicMessages{out:sourceGhostError(n,label,invalid)}
}
func (t *scopedIdSafety) singleIn(s *sourcebase.AttributeScope,n ast.PExpression) bool {
	if !t.andExpr.ValidIn(s,n) { return false }
	_,ok:=st.Single.Unapply(t.exprType(s,n))
	return ok
}
func (t *scopedIdSafety) multiIn(s *sourcebase.AttributeScope,n ast.PExpression,index int) bool {
	return t.andExpr.ValidIn(s,n) && scopedSourceIdTupleValid(t.exprType(s,n),index)
}
func (t *scopedIdSafety) paramsIn(s *sourcebase.AttributeScope,args []ast.PParameter) bool {
	for _,a:=range args { if !t.miscDef(s,a) { return false } }
	return true
}
func (t *scopedIdSafety) actualIn(s *sourcebase.AttributeScope,id ast.PIdnNode,e st.ActualRegular) ValidityMessages {
	opt:=func(o ast.SourceAstOption[ast.PType]) bool { return o.IsDefined() && t.andType.ValidIn(s,o.Get()) }
	one:=func(o ast.SourceAstOption[ast.PExpression]) bool { return o.IsDefined() && t.singleIn(s,o.Get()) }
	switch x:=e.(type) {
	case *st.SingleConstant:
		cyclicMsg:=t.sourceIsNotCyclicIn(s,x.Exp,scopedSourceConstantSingleton(x))
        if !cyclicMsg.Valid(){return cyclicMsg}
		return scopedValidity(opt(x.Opt) || t.singleIn(s,x.Exp))
	case *st.SingleLocalVariable: return scopedValidity(opt(x.Opt()) || one(x.Exp()))
	case *st.MultiLocalVariable: return scopedValidity(t.multiIn(s,x.Exp,x.Idx))
	case *st.GlobalVariable:
		if x.IsSingleModeDecl { return scopedValidity(opt(x.TypOpt) || one(x.ExpOpt)) }
		return scopedValidity(!x.ExpOpt.IsDefined() || t.multiIn(s,x.ExpOpt.Get(),x.Idx))
	case *st.Function:
		return scopedValidity(t.paramsIn(s,x.Args()) && t.miscType(s,x.Result())!=st.UnknownType)
	case *st.Closure:
		return scopedValidity(t.paramsIn(s,x.Args()) && t.miscType(s,x.Result())!=st.UnknownType)
	case *st.NamedType,*st.RangeEnumerateVariable,*st.MethodImpl,*st.MethodSpec,*st.Import,*st.Wildcard:
		return scopedValidity(true)
	case *st.TypeAlias: return scopedValidity(t.andType.ValidIn(s,x.Decl.Right))
	case *st.InParameter: return scopedValidity(t.andType.ValidIn(s,x.Decl.Typ))
	case *st.ReceiverParameter: return scopedValidity(t.andType.ValidIn(s,x.Decl.Typ))
	case *st.OutParameter: return scopedValidity(t.andType.ValidIn(s,x.Decl.Typ))
	case *st.TypeSwitchVariable:
		if term,ok:=t.typeSwitch(s,id); ok { return scopedValidity(t.andType.ValidIn(s,term)) }
		return scopedValidity(t.andExpr.ValidIn(s,x.Decl.Exp))
	case *st.RangeVariable: return scopedValidity(scopedSourceIdTupleValid(t.miscType(s,x.Exp),x.Idx))
	case *st.Field: return scopedValidity(t.andType.ValidIn(s,x.Decl.Typ))
	case *st.Embbed: return scopedValidity(t.miscDef(s,x.Decl.Typ))
	}
	util.Violation("untypable"); return nil
}
func (t *scopedIdSafety) ghostIn(s *sourcebase.AttributeScope,e st.GhostRegular) ValidityMessages {
	switch x:=e.(type) {
	case *st.BoundVariable,*st.AdtDiscriminator,*st.BuiltInFPredicate,*st.BuiltInMPredicate: return scopedValidity(true)
	case st.Predicate: return scopedValidity(t.paramsIn(s,x.Args()))
	case *st.DomainFunction: return scopedValidity(x.Result().Outs.Len()==1 && t.paramsIn(s,x.Args()) && t.miscDef(s,x.Result()))
	case *st.AdtClause:
		for _,ds:=range x.Decl.Args.Values() {
			for _,f:=range ds.Fields.Values() { if !t.andType.ValidIn(s,f.Typ) { return scopedValidity(false) } }
		}
		return scopedValidity(true)
	case *st.AdtDestructor: return t.andType.ApplyIn(s,x.Decl.Typ)
	case *st.MatchVariable:
		switch n:=x.P.(type) {
		case *ast.PMatchAdt:
			_,ok:=x.Context().(scopedSymbolContext).SymbTypeIn(s,n.Clause).(*st.AdtClauseT)
			return scopedValidity(ok)
		case ast.PExpression: return scopedValidity(true)
		default: return scopedValidity(false)
		}
	case *st.ClosureSpec: return scopedValidity(t.paramsIn(s,x.Args()) && t.miscType(s,x.Result())!=st.UnknownType)
	}
	util.Violation("untypable"); return nil
}

