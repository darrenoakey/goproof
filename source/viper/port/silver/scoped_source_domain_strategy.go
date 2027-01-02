// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Strategy.scala399/507 and original Domain primary fields with actual
// List/Vector concrete receiver families; selected unmatched children.
package silver
import(
 "gobra-direct/viper/rt"
)
func sourceDomainRewriteSeq[A Node](v SourceDomainSeq[A],rewrite func(Node)(Node,bool))(SourceDomainSeq[A],bool){
 return sourceLibrarySeqMap(v,func(x A)(A,bool){
    var no A
    n,known:=rewrite(x);if !known{return no,false}
    result,ok:=n.(A);return result,ok&&sourcePureFunctionNodeOwned(result)
 })
}
func sourceDomainRewriteEqual[A Node](a,b SourceDomainSeq[A],equal func(Node,Node)(bool,bool))(bool,bool){
 return sourceLibrarySeqEqual(a,b,func(x,y A)(bool,bool){return equal(x,y)})
}
func ScopedSourceRewriteDomainChildren(d *Domain,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Domain,bool){
 f,opt,known:=scopedSourceDomainFields(d);if !known||rewrite==nil||equal==nil{return nil,false}
 c:=d.Children();if len(c)!=5{return nil,false}
 name,ok:=c[0].(string);if !ok||name!=d.name{return nil,false}
 if !sourceDomainMetadataSlot(c[1],d.functions,f.Functions)||!sourceDomainMetadataSlot(c[2],d.axioms,f.Axioms)||!sourceDomainMetadataSlot(c[3],d.typVars,f.TypVars){return nil,false}
 optSlot,ok:=c[4].(rt.Option[rt.Map[string,string]]);if !ok||!sourceInterpretationOptionMatches(optSlot,opt){return nil,false}
 // Original unchanged String, three strict independent maps, then
 // actual None Option.map has no element callback and retains None.
 funcs,known:=sourceDomainRewriteSeq(f.Functions,rewrite);if !known{return nil,false}
 axioms,known:=sourceDomainRewriteSeq(f.Axioms,rewrite);if !known{return nil,false}
 vars,known:=sourceDomainRewriteSeq(f.TypVars,rewrite);if !known{return nil,false}
 mappedOpt,known:=sourceInterpretationOptionRewrite(opt);if !known{return nil,false}
 mapped:=ScopedSourceMixedDomainFields{Functions:funcs,Axioms:axioms,TypVars:vars}
 c=d.Children();if len(c)!=5{return nil,false}
 current,ok:=c[0].(string);if !ok{return nil,false}
 same,known:=SourceCauseStringEqual(current,name);if !known{return nil,false}
 if same{
    if !sourceDomainMetadataSlot(c[1],d.functions,f.Functions){return nil,false}
    same,known=sourceDomainRewriteEqual(f.Functions,funcs,equal);if !known{return nil,false}
 }
 if same{
    if !sourceDomainMetadataSlot(c[2],d.axioms,f.Axioms){return nil,false}
    same,known=sourceDomainRewriteEqual(f.Axioms,axioms,equal);if !known{return nil,false}
 }
 if same{
    if !sourceDomainMetadataSlot(c[3],d.typVars,f.TypVars){return nil,false}
    same,known=sourceDomainRewriteEqual(f.TypVars,vars,equal);if !known{return nil,false}
 }
 if same{
    v,ok:=c[4].(rt.Option[rt.Map[string,string]]);if !ok||!sourceInterpretationOptionMatches(v,opt){return nil,false}
    same,known=sourceInterpretationOptionEqual(opt,mappedOpt);if !known{return nil,false}
    if same{return d,true}
 }
 _=RewritableObj.primaryConstructors(d)
 metadata:=d.GetMetadata();if len(metadata)!=3{return nil,false}
 pos,ok:=metadata[0].(Position);if !ok{return nil,false}
 info,ok:=metadata[1].(Info);if !ok{return nil,false}
 trafo,ok:=metadata[2].(ErrorTrafo);if !ok{return nil,false}
 switch{
 case ScopedSourceDomainVectorMarked(d):return NewScopedSourceVectorDomain(name,ScopedSourceDomainVectorFields{Functions:funcs.vector,Axioms:axioms.vector},pos,info,trafo)
 case ScopedSourceDomainListMarked(d):return sourceNewListDomainWithInterpretation(name,ScopedSourceDomainListFields{Functions:funcs.list,Axioms:axioms.list,TypVars:vars.list},mappedOpt,pos,info,trafo)
 case ScopedSourceDomainMixedMarked(d):return NewScopedSourceMixedDomain(name,mapped,pos,info,trafo)
 default:return nil,false
 }
}
