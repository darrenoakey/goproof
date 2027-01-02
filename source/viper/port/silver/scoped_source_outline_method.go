// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Actual selected Silver Program.scala404–432 Method constructor,
// Ast.scala165–166, Visitor.scala139–143 and Nodes.scala source
// subnodes. Closed selected body Label collection; not general deepCollect.
package silver

import "reflect"

// Only actual known fixed products carried by the selected source
// body construction. Do not admit arbitrary plugins or unknown type
// families. No generic Product/reflect traversal.
func scopedSourceOutlineLabelNode(n Node)bool{
    switch x:=n.(type){
    case *Forall,*Exists:
        marked,known:=ScopedSourceQuantifiedProductStatus(n.(QuantifiedExp));if !marked||!known{return false}
    case *Trigger:
        marked,known:=ScopedSourceTriggerProductStatus(x);if !marked||!known{return false}
    case *FieldAccessPredicate:
        if ScopedSourceAccessPermissionMarked(x){if _,known:=ScopedSourceAccessPermissionOption(x);!known{return false}}
    case *MagicWand,*Unfolding,*Applying:
        if !sourcePureFunctionNodeOwned(n){return false}
    case *PredicateAccess:
        if _,known:=ScopedSourcePredicateAccessArgs(x);!known{return false}
    case *PredicateAccessPredicate:
        if !ScopedSourcePredicateAccessPredicateAdmitted(x){return false}
    case *FuncApp:
        if _,known:=ScopedSourceFuncAppArgs(x);!known{return false}
    case *DomainFuncApp:
        if _,_,known:=ScopedSourceDomainAppFields(x);!known{return false}
    case *If:
        if !scopedSourceControlIfBound(x){return false}
    case *While:
        if !ScopedSourceControlWhileAdmitted(x){return false}
    case *Label:
        if !ScopedSourceControlLabelBound(x){return false}
    case *MethodCall:
        if _,_,known:=ScopedSourceMethodCallVectors(x);!known{return false}
    case *Seqn:
        if ScopedSourceOutlineGeneratedLowerMarked(x){if _,_,known:=ScopedSourceOutlineGeneratedLowerFields(x);!known{return false}}
        if ScopedSourceMethodBackAssignmentsMarked(x){
            if _,known:=ScopedSourceMethodBackAssignments(x);!known{return false}
        }
    case *Assert,*Assume,*Inhale,*Exhale,*LocalVarAssign,*FieldAssign,*Goto,
        *LocalVarDecl,*LocalVar,*IntLit,*TrueLit,*FalseLit,*NullLit,
        *FullPerm,*NoPerm,*WildcardPerm,*EpsilonPerm,
        *Not,*Minus,*And,*Or,*Implies,*Add,*Sub,*Mul,*Div,*Mod,
        *LtCmp,*LeCmp,*GtCmp,*GeCmp,*EqCmp,*NeCmp,
        *PermMinus,*FractionalPerm,*PermAdd,*PermSub,*PermMul,*IntPermMul,
        *PermDiv,*PermPermDiv,*PermLtCmp,*PermLeCmp,*PermGtCmp,*PermGeCmp,
        *Field,*FieldAccess,*CurrentPerm,*Old,*LabelledOld,*CondExp,*Asserting,*InhaleExhaleExp,*Let,
        *IntT,*BoolT,*PermT,*RefT,*InternalTypeObjT,*WandT,*TypeVar,*SeqType,*SetType,*MultisetType,*MapType:
    default:return false
    }
    ptr:=reflect.ValueOf(n)
    if ptr.Kind()!=reflect.Pointer||ptr.IsNil(){return false}
    owner,ok:=n.(interface{Self()any})
    return ok&&owner.Self()==n
}

// Actual Seq(this).flatMap(reduceTree(...)) has a standard immutable
// List result. Canonical Nil is the private nil cell; each nonempty
// list's ordered Label occurrences are produced by this one visitor,
// never inferred from a native slice or arbitrary Seq.
type scopedSourceOutlineLabelList struct{
    head *Label
    next *scopedSourceOutlineLabelList
}

// Actual Visitor.reduceTree completes all child reductions in
// Nodes.subnodes order, THEN tests Label PF isDefinedAt. For a match
// Seq(f(n)) ++ vs.flatten prepends the actual current Label to the
// already evaluated child results. Nodes.Subnodes(Seqn) visits only
// LocalVarDecls from its declarations, not duplicate Label declarations.
func scopedSourceOutlineCollectLabels(n Node,root *Seqn,active map[Node]bool)(*scopedSourceOutlineLabelList,bool){
    return scopedSourceCollectLabels(n,root,active,false)
}
func scopedSourceDefaultMethodCollectLabels(root *Seqn)(*scopedSourceOutlineLabelList,bool){
    if !scopedSourceDefaultMethodRootAdmitted(root){return nil,false}
    return scopedSourceCollectLabels(root,root,make(map[Node]bool),true)
}
func scopedSourceCollectLabels(n Node,root *Seqn,active map[Node]bool,defaultMethod bool)(*scopedSourceOutlineLabelList,bool){
    // The original default Method visits its actual distinct return
    // Label(Vector0) as well as ordinary Label(Nil). The Outline
    // generated method domain remains unchanged.
    admitted:=scopedSourceOutlineLabelNode(n)
    if defaultMethod{if label,ok:=n.(*Label);ok&&ScopedSourceMethodReturnLabelBound(label){admitted=true}}
    if !admitted||active[n]{return nil,false}
    if seqn,ok:=n.(*Seqn);ok{
        if seqn==root{
            if defaultMethod{
                if !scopedSourceDefaultMethodRootAdmitted(seqn){return nil,false}
            }else if !scopedSourceOutlineGeneratedBodyAdmitted(seqn){return nil,false}
        }else if ScopedSourceMethodBackAssignmentsMarked(seqn){
            if _,known:=ScopedSourceMethodBackAssignments(seqn);!known{return nil,false}
        }else if defaultMethod&&seqn.sourceDefaultMethodSeqn!=nil{
            if _,known:=scopedSourceDefaultMethodSubnodes(seqn);!known{return nil,false}
        }else if defaultMethod&&scopedSourceOutlineSeqnBound(seqn){
            // Actual known MethodBody CodeLevel block, its inner
            // body+post vector and final return label Seqn.
            switch seqn.sourceOutlineVectors.site{
            case scopedSourceOutlineMethodBodyBlock:
                if !scopedSourceDefaultMethodBodyCoreAdmitted(seqn){return nil,false}
            case scopedSourceOutlineMethodBodyInner:
                if !ScopedSourceMethodBodyInnerAdmitted(seqn){return nil,false}
            case scopedSourceOutlineMethodBodyReturnSeqn:
                if !scopedSourceMethodBodyReturnSeqnBound(seqn){return nil,false}
            default:
                if !scopedSourceOutlineWriterSeqnBound(seqn){return nil,false}
            }
        }else if !scopedSourceOutlineWriterSeqnBound(seqn){return nil,false}
    }
    active[n]=true
    defer delete(active,n)
    children,handled,known:=ScopedSourceMethodSiteSubnodes(n)
    if handled{if !known{return nil,false}}else{children=Nodes.Subnodes(n)}
    reduced:=make([]*scopedSourceOutlineLabelList,len(children))
    for i,child:=range children{
        var known bool
        reduced[i],known=scopedSourceCollectLabels(child,root,active,defaultMethod)
        if !known{return nil,false}
    }
    // Fresh ordered List builder, with no identity assumption for
    // intermediate projected child sequences. Neither its result nor
    // the internal mutable builder is exposed to arbitrary callers.
    var out,tail *scopedSourceOutlineLabelList
    add:=func(label *Label){
        cell:=&scopedSourceOutlineLabelList{head:label}
        if tail==nil{out=cell}else{tail.next=cell}
        tail=cell
    }
    if label,matched:=n.(*Label);matched{add(label)}
    for _,list:=range reduced{
        for cell:=list;cell!=nil;cell=cell.next{add(cell.head)}
    }
    return out,true
}

// Actual Vector.appendedAll: Nil.knownSize is zero and retains the
// original formal vector. Nonempty immutable List.knownSize is -1,
// so StrictOptimizedSeqOps.appendedAll uses a fresh VectorBuilder:
// addAll(originalVector) then addAll(labels List), then result. Only
// Vector0/1 input/result fitting WIDTH are admitted; no deduplication.
func scopedSourceOutlineAppendLabels(declarations ScopedSourceOutlineDeclVector,labels *scopedSourceOutlineLabelList)(ScopedSourceOutlineDeclVector,bool){
    if !declarations.known(){return ScopedSourceOutlineDeclVector{},false}
    if labels==nil{return declarations,true}
    values:=append([]Declaration(nil),declarations.values...)
    for cell:=labels;cell!=nil;cell=cell.next{
        if len(values)>=32||!ScopedSourceControlLabelBound(cell.head){return ScopedSourceOutlineDeclVector{},false}
        values=append(values,cell.head)
    }
    return ScopedSourceOutlineDeclVector{scopedSourceOutlineMappedId(len(values)),values},true
}

type scopedSourceOutlineMethodVectors struct{
    owner *Method
    formalArgs,formalReturns,scopedDecls ScopedSourceOutlineDeclVector
    body ScopedSourceOutlineBodySome
}

// Actual selected nontrusted Method constructor, not a surrogate.
// Source constructor stores its supplied fields, then evaluates
// formalArgs ++ formalReturns BEFORE labels, then append the actual
// selected immutable List to the source Vector. Keep source Some and vectors at this actual
// owner; native fields remain projections for later qualified users.
// Ordinary NewMethod and ordinary checks are untouched.
func ScopedSourceNewOutlineMethod(name string,formalArgs,formalReturns ScopedSourceOutlineDeclVector,pres,posts []Exp,body ScopedSourceOutlineBodySome,pos Position,info Info,errT ErrorTrafo)(*Method,bool){
    if !formalArgs.known()||!formalReturns.known()||!body.Bound(){return nil,false}
    args:=make([]*LocalVarDecl,len(formalArgs.values))
    for i,n:=range formalArgs.values{
        x,ok:=n.(*LocalVarDecl);if !ok||x==nil||x.Self()!=x{return nil,false};args[i]=x
    }
    returns:=make([]*LocalVarDecl,len(formalReturns.values))
    for i,n:=range formalReturns.values{
        x,ok:=n.(*LocalVarDecl);if !ok||x==nil||x.Self()!=x{return nil,false};returns[i]=x
    }
    projection,known:=body.Projection()
    if !known{return nil,false}
    x:=&Method{name:name,formalArgs:args,formalReturns:returns,pres:pres,posts:posts,body:projection}
    x.pos,x.info,x.errT=pos,info,errT
    x.InitSelf(x)
    declarations,known:=formalArgs.concat(formalReturns)
    if !known{return nil,false}
    actualBody:=body.lower.Get()
    labels,known:=scopedSourceOutlineCollectLabels(actualBody,actualBody,make(map[Node]bool))
    if !known{return nil,false}
    declarations,known=scopedSourceOutlineAppendLabels(declarations,labels)
    if !known{return nil,false}
    x.scopedDecls=append([]Declaration(nil),declarations.values...)
    x.sourceOutlineVectors=&scopedSourceOutlineMethodVectors{x,formalArgs,formalReturns,declarations,body}
    return x,true
}
