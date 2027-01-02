// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("math";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scallop";"gobra-direct/viper/silver")
type sourceSaturationWeightsOwner struct{self *ProverSaturationTimeoutWeights;bits [5]uint32}
func sourceNewSaturationWeights(a,b,c,d,e float32)(*ProverSaturationTimeoutWeights,bool){
 x:=&ProverSaturationTimeoutWeights{afterPreamble:a,afterContract:b,afterUnfold:c,afterInhale:d,beforeRepetition:e};x.sourceWeights=&sourceSaturationWeightsOwner{x,[5]uint32{math.Float32bits(a),math.Float32bits(b),math.Float32bits(c),math.Float32bits(d),math.Float32bits(e)}};return x,true
}
func sourceSaturationWeightsKnown(x *ProverSaturationTimeoutWeights)bool{
 return x!=nil&&x.sourceWeights!=nil&&x.sourceWeights.self==x&&x.sourceWeights.bits==[5]uint32{math.Float32bits(x.afterPreamble),math.Float32bits(x.afterContract),math.Float32bits(x.afterUnfold),math.Float32bits(x.afterInhale),math.Float32bits(x.beforeRepetition)}
}
type sourceStateSaturationTimeoutOwner struct{self *ProverStateSaturationTimeout;timeout int32;comment string}
func sourceNewStateSaturationTimeout(timeout int32,comment string)(*ProverStateSaturationTimeout,bool){
 x:=&ProverStateSaturationTimeout{timeout:int(timeout),comment:comment};x.sourceTimeout=&sourceStateSaturationTimeoutOwner{x,timeout,comment};return x,true
}
func sourceStateSaturationTimeoutKnown(x *ProverStateSaturationTimeout)bool{return x!=nil&&x.sourceTimeout!=nil&&x.sourceTimeout.self==x&&x.timeout==int(x.sourceTimeout.timeout)&&x.comment==x.sourceTimeout.comment}
type sourceConfigSaturationWitness struct{
 self *sourceConfigSaturationWitness;config *Config
 owner func(*Config)bool
 weights func(*Config)(*scallop.SourceScallopOption[*ProverSaturationTimeoutWeights],bool)
 timeout func(*Config)(*scallop.SourceScallopOption[int],bool)
 timeoutCompanion,mathMaxClass func()bool
 raw *ProverSaturationTimeoutWeights
}
func(w *sourceConfigSaturationWitness)known(c *Config)bool{return w!=nil&&w.self==w&&w.config==c&&c!=nil&&c.sourceSaturation==w&&w.owner!=nil&&w.owner(c)&&w.weights!=nil&&w.timeout!=nil&&w.timeoutCompanion!=nil&&w.mathMaxClass!=nil}
func sourceRetainConfigSaturation(c *Config,w *sourceConfigSaturationWitness)bool{
 if c==nil||c.sourceSaturation!=nil||w==nil||w.self!=w||w.config!=c||w.owner==nil||!w.owner(c)||w.raw!=nil||w.weights==nil||w.timeout==nil||w.timeoutCompanion==nil||w.mathMaxClass==nil{return false};c.sourceSaturation=w;return true
}
func sourceConfigRawSaturationWeights(c *Config,w *sourceConfigSaturationWitness)(*ProverSaturationTimeoutWeights,bool){
 if !w.known(c){return nil,false}
 return c.rawCombinedSaturationTimeoutWeights_.GetQualified(func()(*ProverSaturationTimeoutWeights,bool){o,k:=w.weights(c);if !k||o==nil{return nil,false};v,k:=o.ToOption();if !k||v.IsEmpty(){return nil,false};raw:=v.Get();if !sourceSaturationWeightsKnown(raw){return nil,false};w.raw=raw;return raw,true},func(v *ProverSaturationTimeoutWeights)bool{return v==w.raw&&sourceSaturationWeightsKnown(v)})
}
func sourceConfigSaturationTimeout(c *Config,w *sourceConfigSaturationWitness)(int32,bool){
 if !w.known(c){return 0,false};o,k:=w.timeout(c);if !k||o==nil{return 0,false};v,k:=o.ToOption();if !k||v.IsEmpty(){return 0,false};i:=v.Get();if int(int32(i))!=i{return 0,false};return int32(i),true
}
func sourceConfigScaleSaturation(c *Config,w *sourceConfigSaturationWitness,weight float32,comment string)(sourceoption.Option[*ProverStateSaturationTimeout],bool){
 var no sourceoption.Option[*ProverStateSaturationTimeout]
 if weight==0{return sourceoption.None[*ProverStateSaturationTimeout](),true}
 timeout,k:=sourceConfigSaturationTimeout(c,w);if !k{return no,false};if timeout==0{return sourceoption.None[*ProverStateSaturationTimeout](),true}
 // Original case-class companion receiver before the first constructor argument,
 // and independent timeout() within weight * timeout.
 if !w.timeoutCompanion(){return no,false};timeout,k=sourceConfigSaturationTimeout(c,w);if !k{return no,false}
 scaled:=float64(weight*float32(timeout));if !w.mathMaxClass(){return no,false};if scaled<10.0{scaled=10.0}
 var i int32
 switch{case math.IsNaN(scaled):i=0;case scaled>=2147483647:i=2147483647;case scaled<=-2147483648:i=-2147483648;default:i=int32(scaled)}
 t,k:=sourceNewStateSaturationTimeout(i,comment);if !k{return no,false};return sourceoption.Some(t),true
}
type sourceConfigSaturationOwner struct{
 self *ProverSaturationTimeoutsT;witness *sourceConfigSaturationWitness
 values [5]sourceoption.Option[*ProverStateSaturationTimeout]
}
func sourceConfigSaturationModuleKnown(x *ProverSaturationTimeoutsT,c *Config,w *sourceConfigSaturationWitness)bool{
 if x==nil||x.config!=c||x.sourceTimeouts==nil||x.sourceTimeouts.self!=x||x.sourceTimeouts.witness!=w||!w.known(c){return false}
 for _,o:=range x.sourceTimeouts.values{if !o.Known(){return false};if o.IsDefined()&&!sourceStateSaturationTimeoutKnown(o.Get()){return false}}
 return true
}
func sourceConfigSaturationModule(c *Config,w *sourceConfigSaturationWitness)(*ProverSaturationTimeoutsT,bool){
 if !w.known(c){return nil,false}
 return c.proverSaturationTimeouts.GetQualified(func()(*ProverSaturationTimeoutsT,bool){
  x:=&ProverSaturationTimeoutsT{config:c};o:=&sourceConfigSaturationOwner{self:x,witness:w}
  for idx,comment:=range []string{"after preamble","after contract","after unfold","after inhale","before repetition"}{
   // Original independent rawCombined Lazy per field before scale.
   weights,k:=sourceConfigRawSaturationWeights(c,w);if !k{return nil,false}
   var weight float32;switch idx{case 0:weight=weights.afterPreamble;case 1:weight=weights.afterContract;case 2:weight=weights.afterUnfold;case 3:weight=weights.afterInhale;case 4:weight=weights.beforeRepetition}
   value,k:=sourceConfigScaleSaturation(c,w,weight,comment);if !k{return nil,false};o.values[idx]=value
  }
  x.sourceTimeouts=o;return x,true
 },func(x *ProverSaturationTimeoutsT)bool{return sourceConfigSaturationModuleKnown(x,c,w)})
}
func sourceConfigAfterPrelude(x *ProverSaturationTimeoutsT)(sourceoption.Option[*ProverStateSaturationTimeout],bool){
 if x==nil||x.sourceTimeouts==nil||!sourceConfigSaturationModuleKnown(x,x.config,x.sourceTimeouts.witness){return sourceoption.Option[*ProverStateSaturationTimeout]{},false};return x.sourceTimeouts.values[0],true
}
func(x *ProverSaturationTimeoutsT)requireOrdinarySaturationTimeouts(){if x.sourceTimeouts!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source Config saturation native Option projection held"})}}
