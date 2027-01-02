// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// PrettyPrinter.scala775–843 selected expression cases. Source
// application primary args, strict family map and separator.
package silver
import(
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
type sourcePrettyExpCallback func(Exp)(*sourcePrettyDoc,bool)
func sourcePrettyMapExp(args SourceDomainSeq[Exp],show sourcePrettyExpCallback)(SourceDomainSeq[*sourcePrettyDoc],bool){
    var no SourceDomainSeq[*sourcePrettyDoc]
    if !args.known()||show==nil{return no,false}
    if args.list.Known(){v,k:=sourcewriterlist.MapQualified(args.list,show);return SourceDomainSeqList(v),k}
    v,k:=sourcewritervec.Map(args.vector,show);return SourceDomainSeqVector(v),k
}
func sourcePrettyCommaLine()*sourcePrettyDoc{return sourcePrettyGroup(sourcePrettyConcat(sourcePrettyChar(','),sourcePrettyLine(" ")))}
func sourcePrettyApp(name string,args SourceDomainSeq[Exp],show sourcePrettyExpCallback)(*sourcePrettyDoc,bool){
    prefix:=sourcePrettyText(name)
    docs,known:=sourcePrettyMapExp(args,show);if !known{return nil,false}
    separated,known:=sourcePrettySSep(docs,sourcePrettyCommaLine());if !known{return nil,false}
    return sourcePrettyConcat(prefix,sourcePrettyParens(separated)),true
}
func sourcePrettyFuncAppArgs(x *FuncApp)(SourceDomainSeq[Exp],bool){
    var no SourceDomainSeq[Exp]
    if ScopedSourceFuncAppListMarked(x){v,k:=ScopedSourceFuncAppListArgs(x);return SourceDomainSeqList(v),k}
    a,k:=ScopedSourceFuncAppArgs(x);if !k||!a.lowerMarked{return no,false}
    return SourceDomainSeqVector(a.lower),true
}
func sourcePrettyPredicateArgs(x *PredicateAccess)(SourceDomainSeq[Exp],bool){
    var no SourceDomainSeq[Exp]
    if sourcePredicateAccessListMarked(x){v,k:=sourcePredicateAccessListArgs(x);return SourceDomainSeqList(v),k}
    a,k:=ScopedSourcePredicateAccessArgs(x);if !k||!a.lowerMarked{return no,false}
    return SourceDomainSeqVector(a.lower),true
}
func sourcePrettyDomainAppArgs(x *DomainFuncApp)(SourceDomainSeq[Exp],bool,bool){
    var no SourceDomainSeq[Exp]
    if sourceTerminationListMapAppMarked(x){
       if !sourceTerminationListMapAppKnown(x){return no,false,false}
       o:=x.sourceTerminationListMapApp
       return SourceDomainSeqList(o.args),o.types.root!=sourceTerminationEmptyListMap,true
    }
    if scopedSourceDomainAppList1Marked(x){
        if !scopedSourceDomainAppList1Known(x){return no,false,false}
        return SourceDomainSeqList(x.sourceDomainAppList1.args),true,true
    }
    if scopedSourceDomainAppVec1Marked(x){
        if !scopedSourceDomainAppVec1Known(x){return no,false,false}
        return SourceDomainSeqVector(x.sourceDomainAppVec1.args),true,true
    }
    if scopedSourceDomainAppMapNMarked(x){
        if !scopedSourceDomainAppMapNKnown(x){return no,false,false}
        o:=x.sourceDomainAppMapN
        return o.args,o.types.owner.source.Len()!=0,true
    }
    a,_,k:=ScopedSourceDomainAppFields(x);if !k||!a.lowerMarked{return no,false,false}
    return SourceDomainSeqVector(a.lower),false,true
}
func sourcePrettyExpBasic(e Exp,show sourcePrettyExpCallback)(*sourcePrettyDoc,bool,bool){
    switch x:=e.(type){
    case *IntLit:
        i:=x.I();if i==nil{return nil,true,false};return sourcePrettyString(i.String()),true,true
    case *TrueLit,*FalseLit:
        opt,k:=sourceSimplifierBool(e);if !k||opt.IsEmpty(){return nil,true,false}
        if opt.Get(){return sourcePrettyString("true"),true,true}
        return sourcePrettyString("false"),true,true
    case *NullLit:return sourcePrettyText("null"),true,true
    case *RefLit:return sourcePrettyText(x.Name()),true,true
    case *BackendValueLit:return sourcePrettyText(x.Value()),true,true
    case *LocalVar:return sourcePrettyText(sourceoption.Some(x.Name()).Get()),true,true
    case *Result:return sourcePrettyText(sourceoption.Some(x.Name()).Get()),true,true
    case *FieldAccess:
        rcv,field:=x.Rcv(),x.Field()
        a,k:=show(rcv);if !k{return nil,true,false}
        left:=sourcePrettyConcat(a,sourcePrettyText("."))
        if field==nil||field.Self()!=field{return nil,true,false}
        return sourcePrettyConcat(left,sourcePrettyText(field.Name())),true,true
    case *PredicateAccess:
        args,k:=sourcePrettyPredicateArgs(x);if !k{return nil,true,false}
        name:=x.PredicateName()
        v,k:=sourcePrettyApp(name,args,show);return v,true,k
    case *Old:
        actual:=x.Exp()
        prefix:=sourcePrettyText("old")
        d,k:=show(actual);if !k{return nil,true,false}
        return sourcePrettyConcat(prefix,sourcePrettyParens(d)),true,true
    case *LabelledOld:
        actual,label:=x.Exp(),x.OldLabel()
        prefix:=sourcePrettyConcat(sourcePrettyText("old"),sourcePrettyBrackets(sourcePrettyText(label)))
        d,k:=show(actual);if !k{return nil,true,false}
        return sourcePrettyConcat(prefix,sourcePrettyParens(d)),true,true
    case *WildcardPerm:return sourcePrettyText("wildcard"),true,true
    case *FullPerm:return sourcePrettyText("write"),true,true
    case *NoPerm:return sourcePrettyText("none"),true,true
    case *EpsilonPerm:return sourcePrettyText("epsilon"),true,true
    case *CurrentPerm:
        actual:=x.Res()
        prefix:=sourcePrettyText("perm")
        d,k:=show(actual);if !k{return nil,true,false}
        return sourcePrettyConcat(prefix,sourcePrettyParens(d)),true,true
    case *FieldAccessPredicate,*PredicateAccessPredicate:
        ap:=e.(AccessPredicate)
        if _,k:=ScopedSourceAccessPermissionOption(ap);!k{return nil,true,false}
        // Original extractor exposes actual derived permission.
        pair:=sourceoption.Some(&sourceAccessNodesPair{ap.Loc(),ap.Perm()}).Get()
        prefix:=sourcePrettyText("acc")
        loc,k:=show(pair.loc);if !k{return nil,true,false}
        left:=sourcePrettyConcat(loc,sourcePrettyText(","))
        permission,k:=show(pair.perm);if !k{return nil,true,false}
        return sourcePrettyConcat(prefix,sourcePrettyParens(sourcePrettySpaced(left,permission))),true,true
    case *FuncApp:
        name:=x.Funcname()
        args,k:=sourcePrettyFuncAppArgs(x);if !k{return nil,true,false}
        v,k:=sourcePrettyApp(name,args,show);return v,true,k
    case *DomainFuncApp:
        name:=x.Funcname()
        args,nonEmpty,k:=sourcePrettyDomainAppArgs(x);if !k{return nil,true,false}
        v,k:=sourcePrettyApp(name,args,show);if !k{return nil,true,false}
        if !nonEmpty{return v,true,true}
        left:=sourcePrettyConcat(v,sourcePrettyChar(':'))
        typ,k:=sourcePrettyType(x.Typ(),make(map[Type]bool));if !k{return nil,true,false}
        return sourcePrettyParens(sourcePrettySpaced(left,typ)),true,true
    default:return nil,false,true
    }
}
