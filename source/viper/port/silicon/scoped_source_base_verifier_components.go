// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original concrete stateless StateFormatter/ChunkFactory and
// DefaultQuantifierSupporter retained TriggerGenerator constructor.
// All other stateful operations remain held.
package silicon
import "gobra-direct/viper/silver"
func sourceNewDefaultStateFormatter()*DefaultStateFormatter{x:=&DefaultStateFormatter{};x.sourceFormatter=x;return x}
func sourceDefaultStateFormatterKnown(x *DefaultStateFormatter)bool{return x!=nil&&x.sourceFormatter==x}
func(x *DefaultStateFormatter)requireOrdinarySourceFormatter(){if x.sourceFormatter!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected DefaultStateFormatter native method held"})}}
func sourceNewDefaultChunkFactory()*DefaultChunkFactory{x:=&DefaultChunkFactory{};x.sourceFactory=x;return x}
func sourceDefaultChunkFactoryKnown(x *DefaultChunkFactory)bool{return x!=nil&&x.sourceFactory==x}
func(x *DefaultChunkFactory)requireOrdinarySourceChunkFactory(){if x.sourceFactory!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected DefaultChunkFactory native method held"})}}
func sourceNewDefaultQuantifierSupporter(g *TriggerGenerator)(*DefaultQuantifierSupporter,bool){if !sourceTriggerGeneratorKnown(g){return nil,false};x:=&DefaultQuantifierSupporter{triggerGenerator:g};x.sourceSupporter=x;return x,true}
func sourceDefaultQuantifierSupporterKnown(x *DefaultQuantifierSupporter)bool{return x!=nil&&x.sourceSupporter==x&&sourceTriggerGeneratorKnown(x.triggerGenerator)}
