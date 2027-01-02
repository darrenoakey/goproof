// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original Strategy.scala399/507 and Rewritable.scala43–84 actual
// selected source Program primary six distinct List child collections.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceProgramRewriteList[A Member](v sourcewriterlist.List[A],rewrite func(Node)(Node,bool))(sourcewriterlist.List[A],bool){
 return sourcewriterlist.MapQualified(v,func(member A)(A,bool){
    var no A
    next,known:=rewrite(member);if !known{return no,false}
    result,ok:=next.(A);return result,ok&&sourcePureFunctionNodeOwned(result)
 })
}
func sourceProgramRewriteListEqual[A Member](a,b sourcewriterlist.List[A],equal func(Node,Node)(bool,bool))(bool,bool){
 return sourcewriterlist.Equal(a,b,func(x,y A)(bool,bool){return equal(x,y)})
}
func sourceProgramReadChildren(p *Program)(ScopedSourceProgramFields,bool){
 var no ScopedSourceProgramFields
 f,known:=ScopedSourceProgramFieldsOf(p);if !known{return no,false}
 c:=p.Children()
 if len(c)!=6||!sourceProgramMetadataSlot(c[0],p.domains,f.Domains)||!sourceProgramMetadataSlot(c[1],p.fields,f.Fields)||
 !sourceProgramMetadataSlot(c[2],p.functions,f.Functions)||!sourceProgramMetadataSlot(c[3],p.predicates,f.Predicates)||
 !sourceProgramMetadataSlot(c[4],p.methods,f.Methods)||!sourceProgramMetadataSlot(c[5],p.extensions,f.Extensions){return no,false}
 return f,true
}
func sourceProgramChildrenEqual(p *Program,f,mapped ScopedSourceProgramFields,equal func(Node,Node)(bool,bool))(bool,bool){
 c:=p.Children();if len(c)!=6||!sourceProgramMetadataSlot(c[0],p.domains,f.Domains){return false,false}
 same,known:=sourceProgramRewriteListEqual(f.Domains,mapped.Domains,equal);if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[1],p.fields,f.Fields){return false,false}
 same,known=sourceProgramRewriteListEqual(f.Fields,mapped.Fields,equal);if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[2],p.functions,f.Functions){return false,false}
 same,known=sourceProgramRewriteListEqual(f.Functions,mapped.Functions,equal);if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[3],p.predicates,f.Predicates){return false,false}
 same,known=sourceProgramRewriteListEqual(f.Predicates,mapped.Predicates,equal);if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[4],p.methods,f.Methods){return false,false}
 same,known=sourceProgramRewriteListEqual(f.Methods,mapped.Methods,equal);if !known||!same{return same,known}
 if !sourceProgramMetadataSlot(c[5],p.extensions,f.Extensions){return false,false}
 return sourceProgramRewriteListEqual(f.Extensions,mapped.Extensions,equal)
}
func ScopedSourceRewriteProgramChildren(p *Program,rewrite func(Node)(Node,bool),equal func(Node,Node)(bool,bool))(*Program,bool){
 f,known:=sourceProgramReadChildren(p);if !known||rewrite==nil||equal==nil{return nil,false}
 domains,known:=sourceProgramRewriteList(f.Domains,rewrite);if !known{return nil,false}
 fields,known:=sourceProgramRewriteList(f.Fields,rewrite);if !known{return nil,false}
 functions,known:=sourceProgramRewriteList(f.Functions,rewrite);if !known{return nil,false}
 predicates,known:=sourceProgramRewriteList(f.Predicates,rewrite);if !known{return nil,false}
 methods,known:=sourceProgramRewriteList(f.Methods,rewrite);if !known{return nil,false}
 extensions,known:=sourceProgramRewriteList(f.Extensions,rewrite);if !known{return nil,false}
 mapped:=ScopedSourceProgramFields{Domains:domains,Fields:fields,Functions:functions,Predicates:predicates,Methods:methods,Extensions:extensions}
 same,known:=sourceProgramChildrenEqual(p,f,mapped,equal)
 if !known{return nil,false};if same{return p,true}
 // Original primary mirror lookup then actual metadata only on
 // changed first-list result, direct retained source constructor.
 _=RewritableObj.primaryConstructors(p)
 metadata:=p.GetMetadata();if len(metadata)!=3{return nil,false}
 pos,ok:=metadata[0].(Position);if !ok{return nil,false}
 info,ok:=metadata[1].(Info);if !ok{return nil,false}
 trafo,ok:=metadata[2].(ErrorTrafo);if !ok{return nil,false}
 return NewScopedSourceProgram(mapped,pos,info,trafo)
}
