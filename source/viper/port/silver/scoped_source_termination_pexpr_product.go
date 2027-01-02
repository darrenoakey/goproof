// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Original ParseAst.scala270/286/890/1052–1064 and
// TerminationPASTExtension.scala33–65 selected primary expression products.
package silver
import("unicode/utf8";"gobra-direct/viper/deps/sourceoption")
func sourceTerminationPExpClass(e PExp)(int,bool){
 if !sourcePNodeOwned(e){return 0,false}
 switch x:=e.(type){
 case *PBoolLit:_,k:=sourceLiteralSubstitutions(x);return 1,k&&sourcePNodeOwned(x.Keyword())&&(x.Keyword().Rs()==True||x.Keyword().Rs()==False)
 case *PNullLit:_,k:=sourceLiteralSubstitutions(x);return 2,k&&sourcePNodeOwned(x.Keyword())&&x.Keyword().Rs()==Null
 case *PResultLit:_,k:=sourceLiteralSubstitutions(x);return 3,k&&sourcePNodeOwned(x.Result())&&x.Result().Rs()==ResultObj
 case *PIdnUseExp:
  _,k:=sourceLiteralSubstitutions(x);if !k{return 0,false}
  _,k=sourceIdnUseFields(x.Idnref());return 4,k
 case *PVersionedIdnUseExp:
  _,k:=sourceLiteralSubstitutions(x);return 5,k
 case *PDecreasesTuple:_,k:=sourcePDecreasesFields(x);return 6,k
 case *PDecreasesWildcard:o,k:=sourcePDecreasesFields(x);return 7,k&&sourcePNodeOwned(o.token)&&o.token.Rs()==PWildcardSym
 case *PDecreasesStar:_,k:=sourcePDecreasesFields(x);return 8,k
 case *PCall:o,k:=sourcePCallFields(x);return 9,k&&o.annotation.IsEmpty()
 case *PPredicateInstance:_,k:=sourcePPredicateInstanceFields(x);return 10,k
 case *PAccPred:o,k:=sourceParserOpFields(x);return 11,k&&o.kind==11
 }
 return 0,false
}
func sourceTerminationDecreasesDelimiterEqual(a,b *PReserved)(bool,bool){
 if !sourcePNodeOwned(a)||!sourcePNodeOwned(b)||a.Rs()!=Comma||b.Rs()!=Comma{return false,false}
 return true,true
}
func sourceTerminationPExpProductEqual(a,b PExp)(bool,bool){
 if !sourcePNodeOwned(a)||!sourcePNodeOwned(b){return false,false}
 // Original Scala universal == uses reference identity first.
 if a==b{return true,true}
 x,xk:=sourceTerminationPExpClass(a);y,yk:=sourceTerminationPExpClass(b)
 if !xk||!yk{return false,false}
 if x!=y{return false,true}
 stringEq:=func(a,b string)(bool,bool){return a==b,utf8.ValidString(a)&&utf8.ValidString(b)}
 switch p:=a.(type){
 case *PBoolLit:return sourcePSpecReservedEqual(p.Keyword(),b.(*PBoolLit).Keyword())
 case *PNullLit:return true,true // validated same original PKw.Null token
 case *PResultLit:return true,true // validated same original PKw.Result
 case *PIdnUseExp:
  other:=b.(*PIdnUseExp)
  left,right:=p.Idnref(),other.Idnref()
  if left==right{return true,true}
  return stringEq(left.Name(),right.Name())
 case *PVersionedIdnUseExp:
  other:=b.(*PVersionedIdnUseExp)
  same,known:=stringEq(p.Name(),other.Name());if !known||!same{return same,known}
  same,known=stringEq(p.Version(),other.Version());if !known||!same{return same,known}
  return stringEq(p.Separator(),other.Separator())
 case *PCall:
  l,_:=sourcePCallFields(p);r,_:=sourcePCallFields(b.(*PCall))
  same,known:=stringEq(l.id.Name(),r.id.Name());if !known||!same{return same,known}
  same,known:=sourceTerminationCallGroupEqual(l.args,r.args);if !known||!same{return same,known}
  // Selected annotation None, same actual canonical source Option.
  return sourceoption.Same(l.annotation,r.annotation),true
 case *PPredicateInstance:
  l,_:=sourcePPredicateInstanceFields(p);r,_:=sourcePPredicateInstanceFields(b.(*PPredicateInstance))
  // Marker first-list singleton, validated actual token before id/args.
  same,known:=stringEq(l.id.Name(),r.id.Name());if !known||!same{return same,known}
  return sourceTerminationCallGroupEqual(l.args,r.args)
 case PDecreasesClause:
  left,_:=sourcePDecreasesFields(p);right,_:=sourcePDecreasesFields(b.(PDecreasesClause))
  if x==8{return true,true} // original Star sole reserved singleton field
  if x==6{
   same,known:=sourcePDelimitedProductEqual(left.tuple,right.tuple,sourceTerminationPExpProductEqual,sourceTerminationDecreasesDelimiterEqual);if !known||!same{return same,known}
  }
  // Wildcard sole token checked above, then original retained condition
  // Option of fresh Tuple2 keyword/expression (keyword PIf singleton).
  return sourceParserDomainOptionEqual(left.condition,right.condition,func(a,b *sourcePDecreasesCondition)(bool,bool){
   if a==nil||b==nil||!sourcePNodeOwned(a.keyword)||!sourcePNodeOwned(b.keyword)||a.keyword.Rs()!=PIfKeyword||b.keyword.Rs()!=PIfKeyword{return false,false}
   if a==b{return true,true}
   return sourceTerminationPExpProductEqual(a.exp,b.exp)
  })
 }
 return false,false
}
func sourceTerminationCallGroupEqual(a,b *sourcePCallGroup)(bool,bool){
 if !sourcePNodeOwned(a)||!sourcePNodeOwned(b){return false,false}
 if a==b{return true,true}
 if !sourcePNodeOwned(a.L())||!sourcePNodeOwned(b.L())||a.L().Rs()!=LParen||b.L().Rs()!=LParen{return false,false}
 same,known:=sourcePDelimitedProductEqual(a.Inner(),b.Inner(),sourceTerminationPExpProductEqual,sourceTerminationDecreasesDelimiterEqual);if !known||!same{return same,known}
 if !sourcePNodeOwned(a.R())||!sourcePNodeOwned(b.R())||a.R().Rs()!=RParen||b.R().Rs()!=RParen{return false,false}
 return true,true
}
