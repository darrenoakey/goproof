// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original TerminationASTExtension45–86 primary fields and eager
// extensionSubnodes. Actual selected Vector tuple and canonical Nil
// literal, retained condition Option; native view is not evidence.
package silver
import(
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/sourcewritervec"
 "gobra-direct/viper/deps/scalavalue"
 "gobra-direct/viper/rt"
)
type sourceDecreasesMeasureOwner struct{
 self DecreasesClause
 tuple SourceDomainSeq[Exp]
 cond sourceoption.Option[Exp]
 nodes SourceDomainSeq[Node]
 check SourceDomainSeq[*ConsistencyError]
 effective Exp
 prettyDoc *sourcePrettyDoc
}
func sourceDecreasesCondKnown(c sourceoption.Option[Exp])bool{
 return c.Known()&&(c.IsEmpty()||sourcePureFunctionNodeOwned(c.Get()))
}
func sourceDecreasesCondProjection(c sourceoption.Option[Exp])rt.Option[Exp]{
 if c.IsEmpty(){return rt.None[Exp]()}
 return rt.Some(c.Get())
}
func sourceDecreasesCondList(c sourceoption.Option[Exp])sourcewriterlist.List[Node]{
 // Actual Option.toSeq via the original implicit Iterable view,
 // immutable Seq factory materializes a List.
 if c.IsEmpty(){return sourcewriterlist.Nil[Node]()}
 return sourcewriterlist.Literal[Node](c.Get())
}
type sourceDecreasesSingleIterable struct{value Node}
func sourceDecreasesTupleNodes(tuple SourceDomainSeq[Exp],c sourceoption.Option[Exp])(SourceDomainSeq[Node],bool){
 var no SourceDomainSeq[Node]
 nodes,known:=sourceDomainCovariant[Exp,Node](tuple);if !known{return no,false}
 // Original implicit Option.option2Iterable: canonical empty
 // Iterable or actual fresh single knownSize1 view, not Option.toSeq.
 if c.IsEmpty(){return sourceDomainConcat(nodes,SourceDomainSeqList(sourcewriterlist.Nil[Node]()))}
 one:=&sourceDecreasesSingleIterable{value:c.Get()}
 return sourceDomainAppMapNAppend(nodes,[]Node{one.value})
}
func NewScopedSourceDecreasesTuple(tuple SourceDomainSeq[Exp],c sourceoption.Option[Exp],pos Position,info Info,errT ErrorTrafo)(*DecreasesTuple,bool){
 if !sourceDomainAppSeqArgsKnown(tuple)||!sourceDecreasesCondKnown(c){return nil,false}
 x:=NewDecreasesTuple(tuple.values(),sourceDecreasesCondProjection(c),pos,info,errT)
 nodes,known:=sourceDecreasesTupleNodes(tuple,c);if !known{return nil,false}
 x.sourceMeasure=&sourceDecreasesMeasureOwner{self:x,tuple:tuple,cond:c,nodes:nodes}
 _,known=sourceDecreasesFields(x);return x,known
}
func NewScopedSourceDecreasesWildcard(c sourceoption.Option[Exp],pos Position,info Info,errT ErrorTrafo)(*DecreasesWildcard,bool){
 if !sourceDecreasesCondKnown(c){return nil,false}
 x:=NewDecreasesWildcard(sourceDecreasesCondProjection(c),pos,info,errT)
 nodes:=SourceDomainSeqList(sourceDecreasesCondList(c))
 x.sourceMeasure=&sourceDecreasesMeasureOwner{self:x,cond:c,nodes:nodes}
 _,known:=sourceDecreasesFields(x);return x,known
}
func NewScopedSourceDecreasesStar(pos Position,info Info,errT ErrorTrafo)(*DecreasesStar,bool){
 // Original inherited condition None then override None, eager pure,
 // extensionSubnodes Nil and Bool. Native concrete fixed projection.
 initial:=sourceoption.None[Exp]()
 if !initial.IsEmpty(){return nil,false}
 x:=NewDecreasesStar(pos,info,errT)
 cond:=sourceoption.None[Exp]()
 nodes:=SourceDomainSeqList(sourcewriterlist.Nil[Node]())
 x.sourceMeasure=&sourceDecreasesMeasureOwner{self:x,cond:cond,nodes:nodes}
 _,known:=sourceDecreasesFields(x);return x,known
}
func ScopedSourceDecreasesMarked(x DecreasesClause)bool{
 switch v:=x.(type){
 case *DecreasesTuple:return v!=nil&&v.sourceMeasure!=nil
 case *DecreasesWildcard:return v!=nil&&v.sourceMeasure!=nil
 case *DecreasesStar:return v!=nil&&v.sourceMeasure!=nil
 };return false
}
func sourceDecreasesFields(x DecreasesClause)(*sourceDecreasesMeasureOwner,bool){
 if !ScopedSourceDecreasesMarked(x)||!sourcePureFunctionNodeOwned(x){return nil,false}
 var owner *sourceDecreasesMeasureOwner
 switch v:=x.(type){
 case *DecreasesTuple:
    owner=v.sourceMeasure
    if !sourceDomainAppSeqArgsKnown(owner.tuple)||!owner.tuple.matches(v.tupleExpressions){return nil,false}
 case *DecreasesWildcard:
    if v.sourceGlobalWildcard!=nil{return nil,false}
    owner=v.sourceMeasure
    if owner.tuple.known(){return nil,false}
 case *DecreasesStar:
    owner=v.sourceMeasure
    if owner.tuple.known()||!owner.cond.Known()||!owner.cond.IsEmpty()||!owner.nodes.list.Known()||!owner.nodes.list.IsEmpty(){return nil,false}
 default:return nil,false
 }
 if owner.self!=x||!sourceDecreasesCondKnown(owner.cond)||!owner.nodes.known(){return nil,false}
 c:=x.Condition()
 if c.IsEmpty()!=owner.cond.IsEmpty()||c.IsDefined()&&c.Get()!=owner.cond.Get(){return nil,false}
 return owner,true
}
func ScopedSourceDecreasesMeasureFields(x DecreasesClause)(SourceDomainSeq[Exp],sourceoption.Option[Exp],bool){
 var no SourceDomainSeq[Exp];var noCond sourceoption.Option[Exp]
 owner,known:=sourceDecreasesFields(x);if !known{return no,noCond,false}
 return owner.tuple,owner.cond,true
}

func sourceDecreasesMeasureHash(m DecreasesClause,hash func(Exp)(uint32,bool))(uint32,bool){
 o,known:=sourceDecreasesFields(m);if !known||hash==nil{return 0,false}
 switch m.(type){
 case *DecreasesTuple:
    tuple,known:=sourceDomainAppSeqHash(o.tuple,hash);if !known{return 0,false}
    c,known:=sourceAccessOptionHash(o.cond,hash);if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("DecreasesTuple",tuple,c)
 case *DecreasesWildcard:
    c,known:=sourceAccessOptionHash(o.cond,hash);if !known{return 0,false}
    return scalavalue.ScalaCaseClassValueHash("DecreasesWildcard",c)
 case *DecreasesStar:return scalavalue.ScalaCaseClassValueHash("DecreasesStar")
 default:return 0,false
 }
}
func sourceDecreasesMeasureEqual(a,b DecreasesClause,equal func(Exp,Exp)(bool,bool))(bool,bool){
 x,xk:=sourceDecreasesFields(a);y,yk:=sourceDecreasesFields(b)
 if !xk||!yk||equal==nil{return false,false}
 if a==b{return true,true}
 switch a.(type){
 case *DecreasesTuple:
    if _,ok:=b.(*DecreasesTuple);!ok{return false,true}
    same,known:=sourceDomainAppSeqEqual(x.tuple,y.tuple,equal);if !known||!same{return same,known}
 case *DecreasesWildcard:if _,ok:=b.(*DecreasesWildcard);!ok{return false,true}
 case *DecreasesStar:_,ok:=b.(*DecreasesStar);return ok,true
 default:return false,false
 }
 return sourceAccessOptionEqual(x.cond,y.cond,equal)
}
func sourceDecreasesConditionSlot(o *sourceDecreasesMeasureOwner,slot any)bool{
 c,ok:=slot.(rt.Option[Exp]);return ok&&c.IsEmpty()==o.cond.IsEmpty()&&(c.IsEmpty()||c.Get()==o.cond.Get())
}
func sourceDecreasesMeasureWithMeta(x DecreasesClause,second []any)(DecreasesClause,bool){
 o,known:=sourceDecreasesFields(x);if !known||len(second)!=3{return nil,false}
 children:=x.Children()
 switch v:=x.(type){
 case *DecreasesTuple:if len(children)!=2||!sourceDomainMetadataSlot(children[0],v.tupleExpressions,o.tuple)||!sourceDecreasesConditionSlot(o,children[1]){return nil,false}
 case *DecreasesWildcard:if len(children)!=1||!sourceDecreasesConditionSlot(o,children[0]){return nil,false}
 case *DecreasesStar:if len(children)!=0{return nil,false}
 default:return nil,false
 }
 pos,ok:=second[0].(Position);if !ok{return nil,false}
 info,ok:=second[1].(Info);if !ok{return nil,false}
 trafo,ok:=second[2].(ErrorTrafo);if !ok{return nil,false}
 switch x.(type){
 case *DecreasesTuple:return NewScopedSourceDecreasesTuple(o.tuple,o.cond,pos,info,trafo)
 case *DecreasesWildcard:return NewScopedSourceDecreasesWildcard(o.cond,pos,info,trafo)
 case *DecreasesStar:return NewScopedSourceDecreasesStar(pos,info,trafo)
 default:return nil,false
 }
}
func sourceDecreasesCheckInput(x DecreasesClause,o *sourceDecreasesMeasureOwner)(SourceDomainSeq[Node],bool){
 switch x.(type){
 case *DecreasesTuple:
    // Original independent concat in lazy check, not eager
    // extensionSubnodes getter.
    return sourceDecreasesTupleNodes(o.tuple,o.cond)
 case *DecreasesWildcard:return SourceDomainSeqList(sourceDecreasesCondList(o.cond)),true
 default:return SourceDomainSeq[Node]{},false
 }
}
func sourceDecreasesCheck(x DecreasesClause,lazy *rt.Lazy[[]*ConsistencyError])[]*ConsistencyError{
 o,known:=sourceDecreasesFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source decreases Check"})}
 result,known:=lazy.GetQualified(func()([]*ConsistencyError,bool){
    input,known:=sourceDecreasesCheckInput(x,o);if !known{return nil,false}
    if input.list.Known(){
        output,k:=sourcewriterlist.FlatMapSeq(input.list,func(n Node)(sourcewriterlist.List[*ConsistencyError],sourcewritervec.SourceWriterEffectVector[*ConsistencyError],bool){
            e,ok:=n.(Exp);if !ok{return sourcewriterlist.List[*ConsistencyError]{},sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},false}
            v,k:=sourceCheckPureList(e);return v,sourcewritervec.SourceWriterEffectVector[*ConsistencyError]{},k
        });if !k{return nil,false}
        o.check=SourceDomainSeqList(output)
    }else{
        var errors []*ConsistencyError
        for i:=0;i<input.vector.Len();i++{
            e,ok:=input.vector.At(i).(Exp);if !ok{return nil,false}
            v,k:=sourceCheckPureList(e);if !k{return nil,false}
            v.Each(func(err *ConsistencyError){errors=append(errors,err)})
        }
        vec,known:=sourcewritervec.BuildFrom(input.vector,errors);if !known{return nil,false}
        o.check=SourceDomainSeqVector(vec)
    }
    return o.check.values(),true
 },func(v []*ConsistencyError)bool{return o.check.matches(v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source decreases Check cache"})};return result
}
func sourceDecreasesEffectiveCondition(x DecreasesClause,lazy *rt.Lazy[Exp])Exp{
 o,known:=sourceDecreasesFields(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source decreases getCondition"})}
 result,known:=lazy.GetQualified(func()(Exp,bool){
    if o.cond.IsEmpty(){o.effective=NewTrueLit(x.Pos(),NoInfo,NoTrafos)}else{o.effective=o.cond.Get()}
    return o.effective,sourcePureFunctionNodeOwned(o.effective)
 },func(v Exp)bool{return v==o.effective&&sourcePureFunctionNodeOwned(v)})
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source decreases getCondition cache"})};return result
}

// Actual TerminationDomainTransformer selected tupleExpressions.map
// retains the concrete source List or Vector; not derived from
// a native TupleExpressions projection.
type ScopedSourceMeasureTypes struct{types SourceDomainSeq[Type]}
func ScopedSourceDecreasesTupleTypes(x *DecreasesTuple)(ScopedSourceMeasureTypes,bool){
    o,known:=sourceDecreasesFields(x);if !known{return ScopedSourceMeasureTypes{},false}
    types,known:=sourceLibrarySeqMap(o.tuple,func(e Exp)(Type,bool){return e.Typ(),true})
    if !known{return ScopedSourceMeasureTypes{},false}
    return ScopedSourceMeasureTypes{types:types},true
}
func(x ScopedSourceMeasureTypes)Collection()(sourcewriterlist.List[Type],sourcewritervec.SourceWriterEffectVector[Type],bool){
    return x.types.list,x.types.vector,x.types.known()
}

// Original direct source Seq.empty or Nil, and explicit/default None
// at the actual three Gobra generated helper families.
func NewScopedSourceEmptyDecreasesTuple(pos Position,info Info,errT ErrorTrafo)*DecreasesTuple{
 tuple:=SourceDomainSeqList(sourcewriterlist.Nil[Exp]())
 condition:=sourceoption.None[Exp]()
 result,known:=NewScopedSourceDecreasesTuple(tuple,condition,pos,info,errT)
 if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source empty decreases tuple"})};return result
}
