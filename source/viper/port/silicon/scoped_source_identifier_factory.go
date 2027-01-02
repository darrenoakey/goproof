// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/silver";"strconv")
type sourceDefaultIdentifierFactoryWitness struct{
 self *sourceDefaultIdentifierFactoryWitness
 counterDefault func()(int32,bool)
 ids *sourceIdentifierModuleWitness
 suffix *sourceSuffixedIdentifierEffects
}
func(w *sourceDefaultIdentifierFactoryWitness)known()bool{return w!=nil&&w.self==w&&w.counterDefault!=nil&&w.ids.known()&&w.suffix.known()}
type sourceDefaultIdentifierFactoryOwner struct{
 self *DefaultIdentifierFactory;witness *sourceDefaultIdentifierFactoryWitness
 namespace,separator string;counter *Counter
}
func sourceNewDefaultIdentifierFactory(namespace string,w *sourceDefaultIdentifierFactoryWitness)(*DefaultIdentifierFactory,bool){
 if !w.known(){return nil,false};x:=&DefaultIdentifierFactory{namespace:namespace}
 // Original new Counter default constructor argument before independent Identifier.defaultSeparator.
 first,k:=w.counterDefault();if !k||first!=0{return nil,false};x.ids=sourceNewCounter(first)
 id,k:=sourceIdentifierModule(w.ids);if !k{return nil,false};sep:=id.sourceIdentifier.defaultSeparator
 x.separator=sep;x.sourceFactory=&sourceDefaultIdentifierFactoryOwner{x,w,namespace,sep,x.ids};return x,true
}
func sourceDefaultIdentifierFactoryKnown(x *DefaultIdentifierFactory)bool{
 if x==nil||x.sourceFactory==nil{return false};o:=x.sourceFactory
 return o.self==x&&o.witness.known()&&o.namespace==x.namespace&&o.separator==x.separator&&o.separator=="@"&&o.counter==x.ids&&sourceCounterKnown(x.ids)
}
func sourceDefaultIdentifierFactoryFresh(x *DefaultIdentifierFactory,name string)(Identifier,bool){
 if !sourceDefaultIdentifierFactoryKnown(x){return nil,false};o:=x.sourceFactory
 // Original SuffixedIdentifier companion receiver before arguments,
 // including actual counter.next and independent separator in interpolation.
 w:=o.witness.suffix;if !w.companion(){return nil,false}
 sep:=x.separator;next,k:=sourceCounterNext(x.ids);if !k{return nil,false}
 suffix:=strconv.FormatInt(int64(next),10)+x.separator+x.namespace
 return sourceSuffixedIdentifierStringBody(name,sep,suffix,w)
}
func sourceDefaultIdentifierFactoryReset(x *DefaultIdentifierFactory)bool{return sourceDefaultIdentifierFactoryKnown(x)&&sourceCounterReset(x.ids)}
func(x *DefaultIdentifierFactory)requireSourceIdentifierFactory(){if !sourceDefaultIdentifierFactoryKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DefaultIdentifierFactory owner unavailable"})}}
