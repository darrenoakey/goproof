// Source: TypeTyping.scala and property/Comparability.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06.
package implementation

import (
    "fmt"
    "gobra-direct/frontend/info/implementation/property"
    "gobra-direct/frontend/info/implementation/resolution"
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
)

type scopedComplexTypeChecks struct {
	parent scopedNodeRelation
	safety *scopedTypeSafety
	pointer *scopedPointerSafety
	u scopedUnderlyingContext
	underlying sourcebase.ScopedEval[st.Type,st.Type]
	symb sourcebase.ScopedEval[ast.PType,st.Type]
	decl *scopedDeclarations
	members *scopedDataMemberSets
	methods *scopedMethodSets
	pureSpec sourcebase.ScopedEval[*ast.PMethodSig,[]sourcebase.Message]
	ghostTermination sourcebase.ScopedEval[*ast.PMethodSig,[]sourcebase.Message]
}
func (t *scopedComplexTypeChecks) comparableIn(s *sourcebase.AttributeScope,typ st.Type) bool {
    return property.ScopedSourceFailedProp(func()string{return fmt.Sprintf("property error: got %v that is not comparable",typ)},!t.sourceComparableCheckIn(s,typ)).Holds()
}
func(t *scopedComplexTypeChecks)sourceComparableCheckIn(s *sourcebase.AttributeScope,typ st.Type)bool{
	x,ok:=st.Single.Unapply(typ)
	if !ok { return false }
	switch y:=t.underlying(s,x).(type) {
	case *st.StructT:
		set:=t.members.fields.ApplyIn(s,y)
		collected,known:=resolution.PrepareSourceMemberCollect(set,
            func(_ string,m st.StructMember)bool{
                switch m.(type){case *st.Field,*st.Embbed:return true;default:return false}
            },
            func(_ string,m st.StructMember)st.Type{
                switch f:=m.(type){
                case *st.Field:return f.Context().(scopedSymbolContext).SymbTypeIn(s,f.Decl.Typ)
                case *st.Embbed:return f.Context().(scopedIdContext).MiscTypeIn(s,f.Decl.Typ)
                default:panic(scopedReceiverCollectionUnavailable{stage:"actual comparable partial function"})
                }
            })
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"comparable struct member collect"})}
        result,known:=collected.Forall(func(f st.Type)bool{return t.comparableIn(s,f)})
        if !known{panic(scopedReceiverCollectionUnavailable{stage:"comparable source Vector forall"})}
        return result
	case *st.SliceT,*st.GhostSliceT,*st.MapT,*st.FunctionT: return false
	default: return true
	}
}
func (t *scopedComplexTypeChecks) ghostFieldsIn(s *sourcebase.AttributeScope,typ st.Type) bool {
	x,ok:=st.Single.Unapply(typ)
	if !ok { return false }
	y,ok:=t.underlying(s,x).(*st.StructT)
	if !ok { return false }
	set:=t.members.fields.ApplyIn(s,y)
	found,known:=set.PrepareSourceExists(func(_ string,p *resolution.SourceMemberPathPair)bool{
        switch f:=p.Member().(type){
        case *st.Field:return f.Ghost() || t.ghostFieldsIn(s,f.Context().(scopedSymbolContext).SymbTypeIn(s,f.Decl.Typ))
        case *st.Embbed:return f.Ghost() || t.ghostFieldsIn(s,f.Context().(scopedIdContext).MiscTypeIn(s,f.Decl.Typ))
        default:return false
        }
    })
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"ghost struct member exists"})}
	return found
}
func (t *scopedComplexTypeChecks) MapIn(s *sourcebase.AttributeScope,n *ast.PMapType) []sourcebase.Message {
    key,elem:=n.Key,n.Elem
    out:=scopedAppendMessages(t.safety.isType.OutIn(s,key),t.safety.isType.OutIn(s,elem))
    out=append(out,sourceGhostError(n,"map key "+key.String()+" is not comparable",!t.comparableIn(s,t.symb(s,key))).values()...)
    return append(out,sourceGhostError(n,"map key "+key.String()+" can neither be a ghost struct nor contain ghost fields",t.ghostFieldsIn(s,t.symb(s,key))).values()...)
}
func (t *scopedComplexTypeChecks) StructIn(s *sourcebase.AttributeScope,n *ast.PStructType,ghost bool) []sourcebase.Message {
    // Original collectFirst then Option.fold(noMessages)(error).
    first:=ast.NewSourceAstNone[*ast.PExplicitGhostStructClause]()
    for _,clause:=range n.Clauses.Values(){
        if g,ok:=clause.(*ast.PExplicitGhostStructClause);ok{
            if _,embedded:=g.Actual.(*ast.PEmbeddedDecl);embedded{
                first=ast.NewSourceAstSome(g)
                break
            }
        }
    }
    var noGhostEmbeddings sourceGhostMessagesVector
    if first.IsEmpty(){
        noGhostEmbeddings=sourceGhostEmptyMessages()
    }else{
        noGhostEmbeddings=sourceGhostError(first.Get(),"embeddings cannot be ghost in a non-ghost struct",!ghost)
    }
    typ:=t.decl.StructSymbTypeIn(s,n,ghost)
    embedded:=newSourceGhostMessagesBuilder()
    for _,e:=range n.Embedded().Values(){
        embedded.addAll(sourceAssignmentPropertyMessages(e,t.pointer.sourceNotEmbeddedPointerResultIn(s,e.Typ)))
    }
    out:=sourceGhostMessageConcat(embedded.result(),noGhostEmbeddings).values()
    // Original complete fields.flatMap before concatenating this region's
    // existing native child out projection to the prior Messages.
    var fieldChecks []sourcebase.Message
    for _,f:=range n.Fields().Values(){
        one:=scopedAppendMessages(t.safety.isType.OutIn(s,f.Typ),
            sourceAssignmentPropertyMessages(f,t.pointer.sourceNotPointerResultIn(s,f.Typ)).values())
        fieldChecks=scopedAppendMessages(fieldChecks,one)
    }
    out=scopedAppendMessages(out,fieldChecks)
    fieldSet:=t.members.fields.ApplyIn(s,typ)
    fieldMessages,known:=fieldSet.PrepareDuplicateMessages(n,func()(uint32,string,bool){
        return preparedDuplicateSubject(n)
    })
    if !known{panic(scopedReceiverCollectionUnavailable{stage:"prepared struct duplicate diagnostics"})}
    out=scopedAppendMessages(out,fieldMessages)
    out=scopedAppendMessages(out,preparedMethodDuplicateErrors(t.methods.addressable.ApplyIn(s,typ),n))
    return scopedAppendMessages(out,sourceGhostError(n,"invalid recursive struct",t.sourceCyclicStructIn(s,n,ast.NewSourceAstNone[*ast.PIdnDef]())).values())
}
func (t *scopedComplexTypeChecks) InterfaceIn(s *sourcebase.AttributeScope,n *ast.PInterfaceType) []sourcebase.Message {
	recursive:=sourceGhostError(n,"invalid recursive interface",t.sourceCyclicInterfaceIn(s,n,ast.NewSourceAstNone[*ast.PIdnDef]()))
    if recursive.len()!=0{return recursive.values()}
	set:=t.methods.addressable.ApplyIn(s,t.decl.InterfaceSymbTypeIn(s,n))
	mayInit,known:=set.PrepareSourceExists(func(_ string,p *resolution.SourceMemberPathPair)bool{
        if m,ok:=p.Member().(*st.MethodSpec);ok{return m.Spec.Spec.MayBeUsedInInit}
        return false
    })
	if !known{panic(scopedReceiverCollectionUnavailable{stage:"interface mayInit member traversal"})}
	out:=scopedAppendMessages(preparedMethodDuplicateErrors(set,n),sourceGhostError(n,"Interface declaration contains methods annotated with 'mayInit'.",mayInit).values())
    var methodMessages []sourcebase.Message
    for _,sig:=range n.MethSpecs.Values(){methodMessages=scopedAppendMessages(methodMessages,t.methodSigIn(s,sig))}
    out=scopedAppendMessages(out,methodMessages)
    return scopedAppendMessages(out,t.sourceContainsRedeclarations(s,n).values())
}
func (t *scopedComplexTypeChecks) methodSigIn(s *sourcebase.AttributeScope,n *ast.PMethodSig) []sourcebase.Message {
    // Original noWildcardMeasures flatMap completes before atomic message.
    measures:=newSourceGhostMessagesBuilder()
    for _,m:=range n.Spec.TerminationMeasures.Values(){
        if w,ok:=m.(*ast.PWildcardMeasure);ok{
            measures.addAll(sourceGhostError(w,"Wildcard termination measures are not allowed in the specifications of interface methods.",true))
        }
    }
    noWildcardMeasures:=measures.result()
    out:=sourceGhostMessageConcat(sourceGhostError(n,"Interface methods cannot be marked as atomic.",n.Spec.IsAtomic),noWildcardMeasures)
    if n.Spec.IsPure{return scopedAppendMessages(out.values(),t.pureSpec(s,n))}
    if n.IsGhost{return scopedAppendMessages(out.values(),t.ghostTermination(s,n))}
    return sourceGhostMessageConcat(out,sourceGhostEmptyMessages()).values()
}

func scopedAddSeen(seen map[string]bool,k string) map[string]bool {
	out:=make(map[string]bool,len(seen)+1)
	for key:=range seen { out[key]=true }
	out[k]=true
	return out
}
func (t *scopedComplexTypeChecks) cyclicStruct(s *sourcebase.AttributeScope,n *ast.PStructType,seen map[string]bool,ctx scopedUnderlyingContext) bool {
	var fields []ast.PType
	for _,f:=range n.Fields().Values() { fields=append(fields,f.Typ) }
	for _,e:=range n.Embedded().Values() {
		switch x:=e.Typ.(type) {
		case *ast.PEmbeddedName: fields=append(fields,x.Typ)
		case *ast.PEmbeddedPointer: fields=append(fields,x.Typ)
		}
	}
	for _,field:=range fields {
		var named ast.PUnqualifiedTypeName
		switch x:=field.(type) {
		case *ast.PStructType:
			if t.cyclicStruct(s,x,seen,t.u) { return true } // pinned this, not ctx.
		case ast.PUnqualifiedTypeName: named=x
		case *ast.PArrayType: named,_=x.Elem.(ast.PUnqualifiedTypeName)
		}
		if named!=nil {
			name:=named.GetName()
			if seen[name] { return true }
			r:=ctx.UnderlyingTypeWithCtxPIn(s,named)
			if child,ok:=r.typ.(*ast.PStructType); r.present && ok {
				if t.cyclicStruct(s,child,scopedAddSeen(seen,name),r.context) { return true }
			}
		}
	}
	return false
}
func (t *scopedComplexTypeChecks) cyclicInterface(s *sourcebase.AttributeScope,n *ast.PInterfaceType,seen map[string]bool,ctx scopedUnderlyingContext) bool {
	for _,entry:=range n.Embedded.Values() {
		x,ok:=entry.Typ.(ast.PUnqualifiedTypeName)
		if !ok { continue }
		name:=x.GetName()
		if seen[name] { return true }
		r:=ctx.UnderlyingTypeWithCtxPIn(s,x)
		if embedded,ok:=r.typ.(*ast.PInterfaceType); r.present && ok {
			if t.cyclicInterface(s,embedded,scopedAddSeen(seen,name),r.context) { return true }
		}
	}
	return false
}
