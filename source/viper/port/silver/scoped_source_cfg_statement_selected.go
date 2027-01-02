// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Statement.scala22 and CfgGenerator.scala78–102 selected complete
// straight-line one-block statementToCfg source route.
package silver
import "gobra-direct/viper/deps/scalachamp"

type sourceCfgStatementEffects struct{
 self *sourceCfgStatementEffects
 phase1 *sourceCfgPhase1Witness
 phase2 *sourceCfgPhase2Witness
 cfg *sourceSilverCfgWitness
 traversal *sourceCfgOneBlockTraversalWitness
 dominators *sourceCfgDominatorsWitness
 generator func()bool
 defaultFlag func(Stmt,int)(bool,bool)
 loopsMapModule func()bool
}
// Opaque selected source witness; no raw native CFG promotion.
type ScopedSourceCfgStatementEffects = sourceCfgStatementEffects
func(w *sourceCfgStatementEffects)known()bool{
 return w!=nil&&w.self==w&&w.phase1.known()&&w.phase2.known()&&w.phase2.phase1==w.phase1&&w.cfg.known()&&w.cfg.phase2==w.phase2&&w.traversal!=nil&&w.traversal.self==w.traversal&&w.traversal.cfg==w.cfg&&w.dominators!=nil&&w.dominators.self==w.dominators&&w.dominators.traversal==w.traversal&&w.generator!=nil&&w.defaultFlag!=nil&&w.loopsMapModule!=nil
}
type sourceCfgComputationPair struct{cfg *SilverCfg;loops scalachamp.Map[SilverBlock,scalachamp.Set[SilverBlock]]}
func sourceCfgComputeStraightline(ast Stmt,preserve bool,w *sourceCfgStatementEffects)(*sourceCfgComputationPair,bool){
 if !w.known(){return nil,false}
 first,k:=sourceCfgNewPhase1(ast,preserve,w.phase1);if !k{return nil,false}
 second,k:=sourceCfgNewPhase2(first,w.phase2);if !k{return nil,false}
 // Original CfgSimplifier receiver before independent phase2.cfg
 // lazy getter; selected prune helper does not demand it again.
 if w.traversal.module==nil||!w.traversal.module("CfgSimplifier"){return nil,false}
 cfg,k:=sourceCfgPhase2Cfg(second,w.cfg);if !k{return nil,false}
 pruned,k:=sourceCfgPruneSingleAfterModule(cfg,w.traversal);if !k{return nil,false}
 loops,k:=sourceCfgPhase2Loops(second,w.loopsMapModule);if !k{return nil,false}
 return &sourceCfgComputationPair{cfg:pruned,loops:loops},true
}
func ScopedSourceStatementToCfgDefaults(ast Stmt,w *ScopedSourceCfgStatementEffects)(*SilverCfg,bool){
 if !w.known()||!sourcePureFunctionNodeOwned(ast){return nil,false}
 // Original caller selected omitted simplify/detect on exact Stmt
 // receiver before method's actual CfgGenerator companion occurrence.
 simplify,k:=w.defaultFlag(ast,1);if !k||!simplify{return nil,false}
 detect,k:=w.defaultFlag(ast,2);if !k||!detect{return nil,false}
 if !w.generator(){return nil,false}
 pair,k:=sourceCfgComputeStraightline(ast,false,w);if !k{return nil,false}
 detected,k:=sourceCfgSingleDetect(pair.cfg,pair.loops,w.dominators);if !k{return nil,false}
 return sourceCfgSimplifySingle(detected,w.traversal)
}
func ScopedSourceCfgKnown(x *SilverCfg)bool{return sourceSilverCfgKnown(x)}
