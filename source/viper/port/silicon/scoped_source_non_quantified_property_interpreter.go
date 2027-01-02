// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PropertyInterpreter eagerly initialized five AST literals
// and current config.withExp before concrete empty heap.flatMap.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceEmptyPropertyInterpreterWitness struct{
 self *sourceEmptyPropertyInterpreterWitness
 class,baseClass func()bool
 literals *silver.ScopedSourcePropertyLiteralWitness
 config func()(*Config,bool)
 debug func(*Config)(bool,bool)
}
func(w *sourceEmptyPropertyInterpreterWitness)known()bool{return w!=nil&&w.self==w&&w.class!=nil&&w.baseClass!=nil&&w.literals!=nil&&w.config!=nil&&w.debug!=nil}
type sourceEmptyPropertyInterpreterOwner struct{
 self *NonQuantifiedPropertyInterpreter;base *PropertyInterpreterBase;w *sourceEmptyPropertyInterpreterWitness
 verifier Verifier;verifierBase *sourceBaseVerifierOwner
 heap sourcewriterlist.List[Chunk]
 nonQuantified sourcewriterlist.List[GeneralChunk]
}
func sourceEmptyPropertyInterpreterKnown(x *NonQuantifiedPropertyInterpreter)bool{
 if x==nil||x.Self()!=x||x.sourcePropertyInterpreter==nil{return false};o:=x.sourcePropertyInterpreter
 if o.self!=x||o.base!=&x.PropertyInterpreterBase||!o.w.known()||o.verifier==nil||o.verifierBase==nil||!sourceBaseVerifierKnown(o.verifierBase.base)||o.verifierBase.self!=o.verifier||x.verifier!=o.verifier||x.heap!=nil||x.nonQuantifiedChunks!=nil||!o.heap.Known()||!o.heap.IsEmpty()||!o.nonQuantified.Known()||!o.nonQuantified.IsEmpty()||x.withExp{return false}
 return silver.ScopedSourcePropertyLiteralKnownFor(x.trueLit,"TrueLit",o.w.literals)&&silver.ScopedSourcePropertyLiteralKnownFor(x.falseLit,"FalseLit",o.w.literals)&&silver.ScopedSourcePropertyLiteralKnownFor(x.nullLit,"NullLit",o.w.literals)&&silver.ScopedSourcePropertyLiteralKnownFor(x.noPerm,"NoPerm",o.w.literals)&&silver.ScopedSourcePropertyLiteralKnownFor(x.fullPerm,"FullPerm",o.w.literals)
}
func(b *PropertyInterpreterBase)requireOrdinaryPropertyInterpreter(){if b.sourcePropertyInterpreter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected PropertyInterpreter native entry held"})}}
func sourcePropertyInterpreterNativeGuard(x PropertyInterpreter){if n,k:=x.(*NonQuantifiedPropertyInterpreter);k&&n!=nil{n.requireOrdinaryPropertyInterpreter()}}
func sourceNewEmptyPropertyInterpreter(p *sourceDefaultConsolidationRoundPending,w *sourceEmptyPropertyInterpreterWitness)(*NonQuantifiedPropertyInterpreter,bool){
 if p==nil||p.self!=p||p.parent==nil||!p.w.known(p.parent)||!w.known(){return nil,false}
 // Original concrete class before mergedChunks and v arguments.
 if !w.class(){return nil,false}
 heap:=p.merged.list;v:=p.parent.v
 if !heap.Known()||!heap.IsEmpty()||v==nil||!w.baseClass(){return nil,false}
 x:=&NonQuantifiedPropertyInterpreter{};x.InitSelf(x)
 // Original abstract superclass eager vals in exact order. Its
 // nested Info companion is not demanded by this constructor.
 var k bool
 x.trueLit,k=silver.ScopedSourceNewPropertyLiteral("TrueLit",w.literals);if !k{return nil,false}
 x.falseLit,k=silver.ScopedSourceNewPropertyLiteral("FalseLit",w.literals);if !k{return nil,false}
 x.nullLit,k=silver.ScopedSourceNewPropertyLiteral("NullLit",w.literals);if !k{return nil,false}
 x.noPerm,k=silver.ScopedSourceNewPropertyLiteral("NoPerm",w.literals);if !k{return nil,false}
 x.fullPerm,k=silver.ScopedSourceNewPropertyLiteral("FullPerm",w.literals);if !k{return nil,false}
 base,k:=sourceConsolidatorBase(v,p.parent.s);if !k{return nil,false}
 c,k:=w.config();if !k||c!=base.config{return nil,false}
 x.withExp,k=w.debug(c);if !k||x.withExp{return nil,false}
 x.verifier=v
 // Original concrete heap.flatMap on actual retained List; empty
 // result is canonical Nil, original partial callback not invoked.
 chunks,k:=sourcewriterlist.FlatMapListIteratorQualified(heap,func(Chunk)(sourcewriterlist.List[GeneralChunk],bool){return sourcewriterlist.List[GeneralChunk]{},false});if !k{return nil,false}
 o:=&sourceEmptyPropertyInterpreterOwner{self:x,base:&x.PropertyInterpreterBase,w:w,verifier:v,verifierBase:base,heap:heap,nonQuantified:chunks}
 x.sourcePropertyInterpreter=o
 return x,sourceEmptyPropertyInterpreterKnown(x)
}
