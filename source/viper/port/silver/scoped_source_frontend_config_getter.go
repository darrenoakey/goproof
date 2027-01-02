// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original SilFrontend.scala117–118 config getter and original
// semantic/consistency independent null guard and flag demand.
package silver
func sourceFrontendConfigValue(b *SilFrontendBase)(*sourceSilFrontendConfig,bool){
 if b==nil||b.fp_==nil||!b.fp_.sourceParserMode||b.config_!=nil{return nil,false}
 if _,known:=b.sourceStateFields();!known{return nil,false}
 c:=b.sourceCLIConfig
 // Original null before configureVerifier assigns. Native config
 // cannot establish a source value.
 if c==nil{return nil,true}
 switch v:=b.ver_.(type){
 case *AstProvidingVerifier:
  if v==nil{return nil,false}
  actual,known:=v.sourceConfigValue();if !known||actual!=c{return nil,false}
 case interface{ScopedSourceSilFrontendConfigValue()(*ScopedSourceSiliconFrontendBaseConfig,bool)}:
  if b.sourceAPIPhaseSelf==nil||b.Self()!=b.sourceAPIPhaseSelf{return nil,false}
  actual,known:=v.ScopedSourceSilFrontendConfigValue();if !known||actual!=c{return nil,false}
 default:return nil,false
 }
 return c,true
}
