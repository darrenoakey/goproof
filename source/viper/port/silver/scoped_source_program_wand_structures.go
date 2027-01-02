// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original Program.magicWandStructures same Lazy, complete deepCollect
// then distinct. Actual MagicWand.structure remains required source witness.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
type ScopedSourceMagicWandStructureWitness struct{
 self *ScopedSourceMagicWandStructureWitness
 program *Program
 structure func(*MagicWand,*Program)(*MagicWand,bool)
}
func NewScopedSourceMagicWandStructureWitness(p *Program,structure func(*MagicWand,*Program)(*MagicWand,bool))(*ScopedSourceMagicWandStructureWitness,bool){
 if _,k:=ScopedSourceProgramFieldsOf(p);!k||structure==nil{return nil,false};w:=&ScopedSourceMagicWandStructureWitness{program:p,structure:structure};w.self=w;return w,true
}
func(w *ScopedSourceMagicWandStructureWitness)Known(p *Program)bool{_,k:=ScopedSourceProgramFieldsOf(p);return k&&w!=nil&&w.self==w&&w.program==p&&w.structure!=nil}
func(w *ScopedSourceMagicWandStructureWitness)Structure(x *MagicWand,p *Program)(*MagicWand,bool){
 if !w.Known(p)||!sourcePermissionNodeProductAdmitted(x){return nil,false};r,k:=w.structure(x,p);return r,k&&sourcePermissionNodeProductAdmitted(r)
}
type sourceProgramWandStructureResult struct{self *sourceProgramWandStructureResult;program *Program;w *ScopedSourceMagicWandStructureWitness;value sourcewriterlist.List[*MagicWand]}
func sourceProgramWandStructures(p *Program,w *ScopedSourceMagicWandStructureWitness)(sourcewriterlist.List[*MagicWand],bool){
 var no sourcewriterlist.List[*MagicWand];if !w.Known(p){return no,false}
 result,k:=p.magicWandStructures.GetQualified(func()(any,bool){
  r:=&sourceChopperVisitorRule[*MagicWand]{defined:func(n Node)bool{_,k:=n.(*MagicWand);return k},apply:func(n Node)(*MagicWand,bool){x,k:=n.(*MagicWand);if !k{return nil,false};return w.Structure(x,p)}}
  all,k:=sourceSiliconQPDeepCollect(p,r);if !k{return nil,false}
  // Original complete collection before distinct builder then
  // independent actual HashSet and actual source List iterator.
  distinct,k:=sourcewriterlist.DistinctIteratorQualified(all,func()(func(*MagicWand)(bool,bool),bool){
   keys,k:=scalachamp.NewOps(sourceQPWandHash,sourceQPWandEqual,func(a,b *MagicWand)(bool,bool){return a==b,sourcePermissionNodeProductAdmitted(a)&&sourcePermissionNodeProductAdmitted(b)});if !k{return nil,false}
   seen,k:=scalachamp.NewSourceDistinctSet(keys);if !k{return nil,false};return seen.Add,true
  });if !k{return nil,false}
  v:=&sourceProgramWandStructureResult{program:p,w:w,value:distinct};v.self=v;return v,true
 },func(value any)bool{v,k:=value.(*sourceProgramWandStructureResult);return k&&v!=nil&&v.self==v&&v.program==p&&v.w==w&&v.value.Known()})
 if !k{return no,false};v,k:=result.(*sourceProgramWandStructureResult);if !k||v==nil||v.self!=v||v.program!=p||v.w!=w||!v.value.Known(){return no,false};return v.value,true
}
func ScopedSourceMagicWandStructureIndex(p *Program,structure *MagicWand,w *ScopedSourceMagicWandStructureWitness)(int32,bool){
 if !sourcePermissionNodeProductAdmitted(structure){return 0,false};v,k:=sourceProgramWandStructures(p,w);if !k{return 0,false}
 // Original Seq.indexOf(elem,0) -> LinearSeq.indexWhere(elem == _,0);
 // drop(0) same List then query-first equality, head before tail.
 var i int32
 for rest:=v;!rest.IsEmpty();rest=sourcewriterlist.DropOne(rest){same,k:=sourceQPWandEqual(structure,sourcewriterlist.Head(rest));if !k{return 0,false};if same{return i,true};i++}
 return -1,true
}
