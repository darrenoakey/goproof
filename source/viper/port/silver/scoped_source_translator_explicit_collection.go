// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Translator.scala actual selected Explicit collection primary List.map
// before curried attachMeta constructor.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
func sourceTranslateExplicitCollection(x POpApp,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)(Exp,bool){
    o,known:=sourceParserOpFields(x);if !known{return nil,false}
    var args sourcewriterlist.List[PExp]
    switch o.kind{
    case 21:args,known=sourceParserCollectionLiteralArgs(o.collectionLiteral)
    case 23:args,known=sourceParserExplicitMapArgs(o.mapLiteral)
    default:return nil,false
    }
    if !known{return nil,false}
    elems:=sourcewriterlist.Map(args,goExp)
    if !sourceExplicitCollectionInput(elems){return nil,false}
    return meta(func(p Position,i Info,t ErrorTrafo)Exp{
        var result Exp
        var k bool
        switch x.(type){
        case *PExplicitSeq:result,k=sourceNewExplicitSeqList(elems,p,i,t)
        case *PExplicitSet:result,k=sourceNewExplicitSetList(elems,p,i,t)
        case *PExplicitMultiset:result,k=sourceNewExplicitMultisetList(elems,p,i,t)
        case *PExplicitMap:result,k=sourceNewExplicitMapList(elems,p,i,t)
        }
        if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Explicit collection translator constructor"})}
        return result
    }),true
}
