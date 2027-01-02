// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Config.scala476 useFlyweight and current Verifier.config demand.
package silicon
import("gobra-direct/viper/deps/scallop";"gobra-direct/viper/silver")
type sourceConfigFlyweightWitness struct{
 self *sourceConfigFlyweightWitness;config *Config
 prover func(*Config)(*scallop.SourceScallopOption[string],bool)
 // Actual source Config constructor/retained field authority; no native
 // raw field or arbitrary option pointer qualifies the original owner.
 owner func(*Config)bool
 lazyKnown bool
}
func(w *sourceConfigFlyweightWitness)known(c *Config)bool{return w!=nil&&w.self==w&&c!=nil&&w.config==c&&c.sourceFlyweight==w&&w.prover!=nil&&w.owner!=nil&&w.owner(c)}
func sourceRetainConfigFlyweight(c *Config,w *sourceConfigFlyweightWitness)bool{
 if c==nil||c.sourceFlyweight!=nil||w==nil||w.self!=w||w.config!=c||w.prover==nil||w.owner==nil||!w.owner(c)||w.lazyKnown{return false}
 c.sourceFlyweight=w;return true
}
func sourceConfigUseFlyweight(c *Config,w *sourceConfigFlyweightWitness)(bool,bool){
 if !w.known(c){return false,false}
 // Original same Config lazy val, not a second source cache. Compute
 // actual option apply then String value equality, once per source owner.
 return c.useFlyweight.GetQualified(func()(bool,bool){
  option,k:=w.prover(c);if !k||option==nil{return false,false}
  value,k:=option.ToOption();if !k||value.IsEmpty(){return false,false} // None.get held
  same,k:=silver.SourceCauseStringEqual(value.Get(),"Z3-API");if !k{return false,false}
  w.lazyKnown=true;return same,true
 },func(bool)bool{return w.lazyKnown})
}
// Retains actual original independent module/current config getter demand;
// caller must supply the real source Verifier module owner and getter.
func sourceCurrentVerifierUseFlyweight(get func()(*Config,bool))(bool,bool){
 if get==nil{return false,false};c,k:=get();if !k||c==nil{return false,false}
 return sourceConfigUseFlyweight(c,c.sourceFlyweight)
}
