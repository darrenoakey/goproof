// Source: typing/IdTyping.scala, typing/ghost/GhostIdTyping.scala and resolution/Enclosing.scala
// at baa53cceb32035d0edf36bad9f132a92a16d8d06 (MPL-2.0; Copyright (c) 2011-2020 ETH Zurich).
package implementation

import (
    "fmt"
    ast "gobra-direct/ast/frontend"
    st "gobra-direct/frontend/info/base"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
    "gobra-direct/viper/rt"
)

type scopedIdContext interface {
    scopedSymbolContext
    ExprTypeIn(*sourcebase.AttributeScope,ast.PExpression) st.Type
    MiscTypeIn(*sourcebase.AttributeScope,ast.PMisc) st.Type
}
type scopedIdTyping struct {
    parent scopedNodeRelation
    bounds util.TypeBounds
    entity sourcebase.ScopedEval[ast.PIdnNode,st.Entity]
    symb sourcebase.ScopedEval[ast.PType,st.Type]
    expr sourcebase.ScopedEval[ast.PExpression,st.Type]
    misc sourcebase.ScopedEval[ast.PMisc,st.Type]
    underlying sourcebase.ScopedEval[st.Type,st.Type]
    builtin sourcebase.ScopedEval[st.BuiltInMemberTag,st.Type]
    typing ScopedTyping[ast.PIdnNode]
    constraints *sourcebase.ScopedParamAttribute[ast.PIdnNode,ast.PNode,ast.SourceTypeSwitchCaseLeftVector,scopedSwitchIdKey]
}

// PIdnNode has structural Scala case-class equality (position is external).
// The switch's ident argument is retained by the strong parameterized cache.
type scopedSwitchIdKey struct { kind uint8; name string }
func scopedSwitchKey(id ast.PIdnNode) scopedSwitchIdKey {
    var kind uint8
    switch id.(type) {
    case *ast.PIdnDef: kind = 1
    case *ast.PIdnUse: kind = 2
    case *ast.PIdnUnk: kind = 3
    case *ast.PWildcard: kind = 4
    default: util.Violation(fmt.Sprintf("unsupported switch identifier %T",id))
    }
    return scopedSwitchIdKey{kind,id.GetName()}
}

func newScopedIdTyping(t *scopedIdTyping, wellDef ScopedWellDefinedness[ast.PIdnNode]) *scopedIdTyping {
    t.constraints = &sourcebase.ScopedParamAttribute[ast.PIdnNode,ast.PNode,ast.SourceTypeSwitchCaseLeftVector,scopedSwitchIdKey]{
        Name:"typeSwitchConstraintsLookup",Node:func(n ast.PNode) *sourcebase.AttributeNode { return n.AttributeNode() },
        Normalize:scopedSwitchKey,Compute:t.findSwitchConstraintsIn,
    }
    t.typing = NewScopedTyping("idType",t.inferIn,wellDef)
    return t
}
func (t *scopedIdTyping) IdTypeIn(s *sourcebase.AttributeScope,id ast.PIdnNode) st.Type {
    return t.typing.ApplyIn(s,id)
}
func (t *scopedIdTyping) findSwitchConstraintsIn(s *sourcebase.AttributeScope,id ast.PIdnNode,n ast.PNode) ast.SourceTypeSwitchCaseLeftVector {
    parents := t.parent.Apply(n)
    if c,ok := n.(*ast.PTypeSwitchCase); ok && len(parents)>0 {
        if sw,ok := parents[0].(*ast.PTypeSwitchStmt); ok && sw.Binder.IsDefined() && sw.Binder.Get().Name==id.GetName() { return c.Left }
    }
    if sw,ok := n.(*ast.PTypeSwitchStmt); ok && sw.Binder.IsDefined() && sw.Binder.Get().Name==id.GetName() {
        return ast.NewSourceTypeSwitchCaseLeftVectorFromBuilderResult(nil)
    }
    if len(parents)>0 { return t.constraints.ApplyIn(s,id,parents[0]) }
    util.Violation("every node, except the root, must have a parent: "+n.String())
    return ast.SourceTypeSwitchCaseLeftVector{}
}
func (t *scopedIdTyping) typeSwitchConstraintIn(s *sourcebase.AttributeScope,id ast.PIdnNode) (ast.PType,bool) {
    cs := t.constraints.ApplyIn(s,id,id)
    if cs.Len()==1 { typ,ok := cs.At(0).(ast.PType); return typ,ok }
    return nil,false
}
func (t *scopedIdTyping) inferIn(s *sourcebase.AttributeScope,id ast.PIdnNode) st.Type {
    switch e := t.entity(s,id).(type) {
    case st.ActualRegular: return t.actualEntityType(s,e,id)
    case st.GhostRegular: return t.ghostEntityType(s,e)
    default: util.Violation(fmt.Sprintf("idType: unexpected entity for %s",id.String())); return nil
    }
}

func scopedIdArgs(s *sourcebase.AttributeScope,ctx scopedIdContext,args []ast.PParameter) []st.Type {
    params := make([]st.Type,len(args))
    for i,a := range args { params[i]=ctx.MiscTypeIn(s,a) }
    return params
}
func (t *scopedIdTyping) ghostEntityType(s *sourcebase.AttributeScope,entity st.GhostRegular) st.Type {
    switch e:=entity.(type) {
    case *st.BoundVariable:
        return t.symb(s,e.Decl.Typ)
    case st.Predicate:
        args:=scopedSourcePredicateArgs(e)
        return st.ScopedSourceNewFunctionT(scopedSourceIdArgs(s,e.Context().(scopedIdContext),args),st.AssertionT)
    case *st.DomainFunction:
        ctx:=e.Context().(scopedIdContext)
        args:=scopedSourceIdArgs(s,ctx,e.Decl.Args)
        return st.ScopedSourceNewFunctionT(args,ctx.MiscTypeIn(s,e.Result().Outs.At(0)))
    case *st.ClosureSpec:
        return scopedSourceIdFunctionType(s,e.Context().(scopedIdContext),e.Decl.Args,e.Result)
    case *st.AdtClause:
        return e.Context().(scopedDeclarationContext).AdtClauseSymbTypeIn(s,e.Decl)
    case *st.MatchVariable:
        ctx := e.Context().(scopedIdContext)
        switch p:=e.P.(type) {
        case *ast.PMatchAdt:
            c,ok := ctx.SymbTypeIn(s,p.Clause).(*st.AdtClauseT)
            if !ok { return st.UnknownType }
            index := -1
            for i,f := range p.Fields.Values() { if f==e.Decl { index=i; break } }
            return c.TypeAt(index)
        case ast.PExpression: return ctx.ExprTypeIn(s,p)
        }
    case *st.BuiltInFPredicate: return t.builtin(s,e.Tag())
    case *st.BuiltInMPredicate: return t.builtin(s,e.Tag())
    }
    util.Violation("untypeable")
    return nil
}

func (t *scopedIdTyping) actualEntityType(s *sourcebase.AttributeScope, entity st.ActualRegular, id ast.PIdnNode) st.Type {
	switch e := entity.(type) {
    case *st.SingleConstant:
        exp,opt,ctx:=e.Exp,e.Opt,e.Context().(scopedIdContext)
        return scopedSourceIdOptionType(s,ctx,opt,func()st.Type{return idSingleType(ctx.ExprTypeIn(s,exp))})
    case *st.SingleLocalVariable:
        exp,opt,ctx:=e.Exp(),e.Opt(),e.Context().(scopedIdContext)
        return scopedSourceIdOptionType(s,ctx,opt,func()st.Type{return idSingleType(ctx.ExprTypeIn(s,exp.Get()))})
    case *st.MultiLocalVariable:
        return scopedSourceIdTupleEntry(e.Context().(scopedIdContext).ExprTypeIn(s,e.Exp),e.Idx)
    case *st.GlobalVariable:
        expOpt,typOpt,idx,single,ctx:=e.ExpOpt,e.TypOpt,e.Idx,e.IsSingleModeDecl,e.Context().(scopedIdContext)
        if single{
            return scopedSourceIdOptionType(s,ctx,typOpt,func()st.Type{return idSingleType(ctx.ExprTypeIn(s,expOpt.Get()))})
        }
        return scopedSourceIdOptionType(s,ctx,typOpt,func()st.Type{return scopedSourceIdTupleEntry(ctx.ExprTypeIn(s,expOpt.Get()),idx)})
	case *st.Function:
        args,result:=e.Decl.Args,e.Decl.Result
        return scopedSourceIdFunctionType(s,e.Context().(scopedIdContext),args,func()*ast.PResult{return result})
	case *st.Closure:
        // Actual nested PFunctionLit/PClosureDecl extractor, not an
        // arbitrary WithArguments native slice projection.
        args,result:=e.Lit.Decl.Args,e.Lit.Decl.Result
        return scopedSourceIdFunctionType(s,e.Context().(scopedIdContext),args,func()*ast.PResult{return result})
	case *st.MethodSpec:
		// This case is only used inside an interface; the receiver is implicit.
        args,result:=e.Spec.Args,e.Spec.Result
        return scopedSourceIdFunctionType(s,e.Context().(scopedIdContext),args,func()*ast.PResult{return result})
	case *st.BuiltInFunction:
		return t.builtin(s, e.Tag())
	case *st.BuiltInType:
		return e.Tag().(st.BuiltInTypeTag).Typ()
	case *st.NamedType:
		return st.SortT
	case *st.TypeAlias:
		return e.Context().(scopedIdContext).SymbTypeIn(s, e.Decl.Right)
	case *st.InParameter:
		return e.Context().(scopedIdContext).SymbTypeIn(s, e.Decl.Typ)
	case *st.ReceiverParameter:
		return e.Context().(scopedIdContext).SymbTypeIn(s, e.Decl.Typ)
	case *st.OutParameter:
		return e.Context().(scopedIdContext).SymbTypeIn(s, e.Decl.Typ)
	case *st.TypeSwitchVariable:
		ctx := e.Context().(scopedIdContext)
		if typ, ok := t.typeSwitchConstraintIn(s, id); ok {
			return ctx.SymbTypeIn(s, typ)
		}
		return ctx.ExprTypeIn(s, e.Decl.Exp)
	case *st.RangeVariable:
		return scopedSourceIdTupleEntry(e.Context().(scopedIdContext).MiscTypeIn(s, e.Exp), e.Idx)
	case *st.RangeEnumerateVariable:
		return t.rangeEnumeratorType(t.underlying(s, e.Context().(scopedIdContext).ExprTypeIn(s, e.Exp.Exp)))
	case *st.Field:
		return e.Context().(scopedIdContext).SymbTypeIn(s, e.Decl.Typ)
	case *st.Embbed:
		return e.Context().(scopedIdContext).MiscTypeIn(s, e.Decl.Typ)
	case *st.Import:
		return st.NewImportT(e.Decl, ast.DefaultPrettyPrinter)
	case *st.Wildcard:
		return t.GetWildcardTypeIn(s, e.Decl)
	default:
		util.Violation(fmt.Sprintf("untypable: %v", entity))
		return nil
	}
}

// IdTyping original opt.map(context.symbType).getOrElse(by-name).
// The mapped Some is an actual new retained Option, None remains canonical.
// The alternative expression/tuple callback must not run for Some.
func scopedSourceIdOptionType(s *sourcebase.AttributeScope,ctx scopedIdContext,opt ast.SourceAstOption[ast.PType],otherwise func()st.Type)st.Type{
    var mapped ast.SourceAstOption[st.Type]
    if opt.IsEmpty(){
        mapped=ast.NewSourceAstNone[st.Type]()
    }else{
        mapped=ast.NewSourceAstSome[st.Type](ctx.SymbTypeIn(s,opt.Get()))
    }
    if mapped.IsEmpty(){return otherwise()}
    return mapped.Get()
}

// Original selected args.map(context.typ), then actual result demand.
// Extractor callsites capture result, getter callsites defer it until
// the strict argument map has completed.
func scopedSourceIdArgs(s *sourcebase.AttributeScope,ctx scopedIdContext,args ast.SourceParameterVector)st.ScopedSourceFrontendTypeVector{
    return st.ScopedSourceMapParameterTypes(args,func(arg ast.PParameter)st.Type{return ctx.MiscTypeIn(s,arg)})
}
func scopedSourceIdFunctionType(s *sourcebase.AttributeScope,ctx scopedIdContext,args ast.SourceParameterVector,result func()*ast.PResult)*st.FunctionT{
    params:=scopedSourceIdArgs(s,ctx,args)
    return st.ScopedSourceNewFunctionT(params,ctx.MiscTypeIn(s,result()))
}
func scopedSourcePredicateArgs(p st.Predicate)ast.SourceParameterVector{
    switch x:=p.(type){
    case *st.FPredicate:if x!=nil&&x.Decl!=nil{return x.Decl.Args}
    case *st.MPredicateImpl:if x!=nil&&x.Decl!=nil{return x.Decl.Args}
    case *st.MPredicateSpec:if x!=nil&&x.Decl!=nil{return x.Decl.Args}
    }
    panic(scopedReceiverCollectionUnavailable{stage:"actual source Predicate parameter Vector"})
}

// Actual original require and reference-eq indexWhere on the source
// left projection. Ordinary blankAssigneeIndex remains separate.
func sourceBlankAssigneeIndex(n ast.PNode,left []ast.PNode)int{
    valid:=false
    switch n.(type){case ast.PIdnNode,*ast.PBlankIdentifier:valid=true}
    rt.Require(valid,nil)
    for i,node:=range left{if n==node{return i}}
    util.Violation("did not find expression corresponding to "+n.String())
    return -1 // unreachable
}
func sourceBlankTupleLift(tuple *st.InternalTupleT,pos int)st.Type{
    if tuple.ScopedSourceTupleVectorMarked(){
        vec,known:=tuple.ScopedSourceTupleVector()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual blank assignee tuple Vector"})}
        size,known:=vec.ScopedSourceSize()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual blank assignee tuple size"})}
        var found ast.SourceAstOption[st.Type]
        if pos>=0&&pos<size{found=ast.NewSourceAstSome(vec.ScopedSourceAt(pos))}else{found=ast.NewSourceAstNone[st.Type]()}
        if found.IsEmpty(){return st.UnknownType}
        return found.Get()
    }
    // Genuinely unmarked legacy projection is not a source Vector witness.
    entries:=tuple.Ts()
    if pos>=0&&pos<len(entries){return entries[pos]}
    return st.UnknownType
}
func (t *scopedIdTyping) GetBlankAssigneeTypeIn(s *sourcebase.AttributeScope,n ast.PNode,left []ast.PNode,right []ast.PExpression)st.Type{
    pos:=sourceBlankAssigneeIndex(n,left)
    switch property.StrictAssignMode(len(left),len(right)){
    case property.Single:return t.expr(s,right[pos])
    case property.Multi:
        switch typ:=t.expr(s,right[0]).(type){
        case *st.InternalTupleT:return sourceBlankTupleLift(typ,pos)
        case *st.InternalSingleMulti:return sourceBlankTupleLift(typ.Mul(),pos)
        default:return st.UnknownType
        }
    case property.Error,property.Variadic:util.Violation("ill formed assignment")
    }
    panic("unmatched assignment mode")
}
func(t *scopedIdTyping)GetBlankAssigneeTypeRangeIn(s *sourcebase.AttributeScope,n ast.PNode,left []ast.PNode,r *ast.PRange)st.Type{
    pos:=sourceBlankAssigneeIndex(n,left)
    underlying:=t.underlying(s,t.expr(s,r.Exp))
    if ch,ok:=underlying.(*st.ChannelT);ok{
        elem:=ch.Elem()
        if ch.Mod()==st.Recv||ch.Mod()==st.Bi{return elem}
    }
    tuple:=rt.As[*st.InternalSingleMulti](t.misc(s,r)).Mul()
    if tuple.ScopedSourceTupleVectorMarked(){
        vec,known:=tuple.ScopedSourceTupleVector()
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"actual range wildcard tuple Vector"})}
        size,known:=vec.ScopedSourceSize()
        if !known||pos<0||pos>=size{panic(scopedReceiverCollectionUnavailable{stage:"actual range wildcard tuple index"})}
        return vec.ScopedSourceAt(pos)
    }
    return tuple.Ts()[pos]
}

func(t *scopedIdTyping)sourceWildcardDeclaredTypeIn(s *sourcebase.AttributeScope,typ ast.SourceAstOption[ast.PType],otherwise func()st.Type)st.Type{
    var mapped ast.SourceAstOption[st.Type]
    if typ.IsEmpty(){mapped=ast.NewSourceAstNone[st.Type]()}else{mapped=ast.NewSourceAstSome(t.symb(s,typ.Get()))}
    if mapped.IsEmpty(){return otherwise()}
    return mapped.Get()
}

func (t *scopedIdTyping) GetWildcardTypeIn(s *sourcebase.AttributeScope, w *ast.PWildcard) st.Type {
	parents := t.parent.Apply(w)
	if len(parents) == 1 {
		switch p := parents[0].(type) {
		case *ast.PShortVarDecl:
			return t.GetBlankAssigneeTypeIn(s, w, idTypingNodes(p.Left.Values()), p.Right.Values())
        case *ast.PVarDecl:
            return t.sourceWildcardDeclaredTypeIn(s,p.Typ,func()st.Type{return t.GetBlankAssigneeTypeIn(s,w,idTypingNodes(p.Left.Values()),p.Right.Values())})
        case *ast.PConstSpec:
            return t.sourceWildcardDeclaredTypeIn(s,p.Typ,func()st.Type{return t.GetBlankAssigneeTypeIn(s,w,idTypingNodes(p.Left.Values()),p.Right.Values())})
		case *ast.PShortForRange:
			return t.GetBlankAssigneeTypeRangeIn(s, w, idTypingNodes(p.Shorts.Values()), p.Range)
		case *ast.PRange:
			if w == p.Enumerated {
				return t.rangeEnumeratorType(t.underlying(s, t.expr(s, p.Exp)))
			}
			util.Violation("did not find expression corresponding to " + w.String())
		}
	}
	panic(rt.NewNotImplementedError("an implementation is missing")) // actual Scala ???
}

func (t *scopedIdTyping) rangeEnumeratorType(typ st.Type) st.Type {
	switch ty := typ.(type) {
	case *st.SliceT, *st.ArrayT:
		return st.NewIntT(t.bounds.Int)
	case *st.MapT:
		return st.NewSetT(ty.Key())
	default:
		util.Violation(fmt.Sprintf("type %v is not supported for range", typ))
		return nil
	}
}

// ExprTyping.getBlankIdType: semantic owner of the assignment paths is shared
// with declaration wildcard typing; no new scope is allocated.
func (t *scopedIdTyping) GetBlankIdTypeIn(s *sourcebase.AttributeScope,b *ast.PBlankIdentifier) st.Type {
    parents:=t.parent.Apply(b)
    if len(parents)!=1 { util.Violation("blank identifier always has a parent"); return nil }
    switch p:=parents[0].(type) {
    case *ast.PAssignment: return t.GetBlankAssigneeTypeIn(s,b,idTypingNodes(p.Left.Values()),p.Right.Values())
    case *ast.PAssForRange: return t.GetBlankAssigneeTypeRangeIn(s,b,idTypingNodes(p.Ass.Values()),p.Range)
    case *ast.PSelectAssRecv: panic(rt.NewNotImplementedError("an implementation is missing")) // actual Scala ???
    default: util.Violation(fmt.Sprintf("blank identifier not supported in node %v",p))
    }
    return nil
}
