// Selected actual ScallopConf.performNameGuessing getMethods calls
// routed through original JDK21 Class private public-method path.
// Actual Class metadata, identity hashes, and invocation remain required.
package scallop
func sourceScallopReflectionFromClasses(concreteClass,baseClass func()(*sourceScallopClassMethodData,bool),optionReturnClass *SourceScallopReflectClass)(*SourceScallopReflectionWitness,bool){
 if concreteClass==nil||baseClass==nil||optionReturnClass==nil||optionReturnClass.self!=optionReturnClass{return nil,false}
 // Both Class demands remain deferred at their original separate sites;
 // getMethods produces fresh Method array before source Scallop filters.
 getMethods:=func(getClass func()(*sourceScallopClassMethodData,bool))func()(*SourceScallopReflectMethodArray,bool){
  return func()(*SourceScallopReflectMethodArray,bool){
   class,known:=getClass();if !known||!class.known(){return nil,false}
   methods,known:=class.getMethods();if !known{return nil,false}
   // Representation wrapper retains exact returned array; no copy.
   array:=&SourceScallopReflectMethodArray{methods:methods}
   return array,array.known()
  }
 }
 return &SourceScallopReflectionWitness{concreteMethods:getMethods(concreteClass),baseMethods:getMethods(baseClass),optionReturnClass:optionReturnClass},true
}
