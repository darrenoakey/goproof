// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Expression.scala478 first-list actual List PredicateAccess args then name.
package silver
import(
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/deps/scalavalue"
)
func sourcePredicateAccessListHash(x *PredicateAccess,hash func(Exp)(uint32,bool))(uint32,bool){
 args,known:=sourcePredicateAccessListArgs(x);if !known||hash==nil{return 0,false}
 a,known:=sourcewriterlist.Hash(args,hash);if !known{return 0,false}
 name,known:=scalavalue.ScalaUTF16StringHash(x.predicateName);if !known{return 0,false}
 return scalavalue.ScalaCaseClassValueHash("PredicateAccess",a,name)
}
func sourcePredicateAccessListEqual(x,y *PredicateAccess,equal func(Exp,Exp)(bool,bool))(bool,bool){
 a,ak:=sourcePredicateAccessListArgs(x);b,bk:=sourcePredicateAccessListArgs(y)
 if !ak||!bk||equal==nil{return false,false}
 if x==y{return true,true}
 same,known:=sourcewriterlist.Equal(a,b,equal);if !known||!same{return same,known}
 return SourceCauseStringEqual(x.predicateName,y.predicateName)
}
func sourcePredicateAccessListTransform(x *PredicateAccess,next func(Exp)(Exp,bool),equal func(Exp,Exp)(bool,bool))(*PredicateAccess,bool){
 args,known:=sourcePredicateAccessListArgs(x);if !known||next==nil||equal==nil{return nil,false}
 c:=x.Children();if len(c)!=2||!sourceProgramMetadataSlot(c[0],x.args2,args){return nil,false}
 name,ok:=c[1].(string);if !ok||name!=x.predicateName{return nil,false}
 mapped,known:=sourcewriterlist.MapQualified(args,next);if !known{return nil,false}
 c=x.Children();if len(c)!=2||!sourceProgramMetadataSlot(c[0],x.args2,args){return nil,false}
 same,known:=sourcewriterlist.Equal(args,mapped,equal);if !known{return nil,false}
 if same{
    old,ok:=c[1].(string);if !ok{return nil,false}
    same,known=SourceCauseStringEqual(old,name);if !known{return nil,false}
 }
 if same{return x,true}
 _=RewritableObj.primaryConstructors(x)
 return sourceNewPredicateAccessList(mapped,name,x.Pos(),x.Info(),x.ErrT())
}
