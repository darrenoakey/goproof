// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// ParseAst.scala1221–1229 actual PAccPred signature-before-args
// eager fields, retained permission default occurrence.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceNewPAccPred(k *PReserved,amount *PGrouped[*PMaybePairArgument[PLocationAccess,PExp]],pos Pos)*PAccPred{
    x:=&PAccPred{op:k,amount:amount}
    x.InitPExp(x,pos)
    x.InitPOpApp()
    // Actual trait deque, then both signature Maps and outer List
    // before independently demanding loc and perm.
    deque:=sourceNewParserDeque[PTypeSubstitution]()
    signatures,known:=sourceParserAccPredSignatures()
    if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred signatures"})}
    loc,known:=sourceAccPredLocation(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred location"})}
    perm,known:=sourceParserAccPredPerm(x);if !known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred permission"})}
    args:=sourcewriterlist.Literal[PExp](loc,perm)
    x.signatures=signatures.Values()
    x.args=args.Values()
    x.sourceOp=&sourceParserOpOwner{self:x,mixin:&x.POpAppMixin,op:k,kind:11,args:args,signatures:signatures,deque:deque,native:x.typeSubstitutions_,accAmount:amount,accLoc:loc,accPerm:perm}
    if _,known:=sourceParserOpFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PAccPred owner"})}
    return x
}
