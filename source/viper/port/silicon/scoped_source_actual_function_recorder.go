// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionRecorder.scala58–70 selected ActualFunctionRecorder
// Left(FunctionData) default constructor. Actual erased literal owners,
// all positive recording and raw compatibility projections held.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceActualRecorderWitness struct{
 self *sourceActualRecorderWitness
 module, leftModule, leftClass, class func()bool
 defaultDemand func(int)bool
 mapModule,mapVarargs func()bool
 mapIterator func()(bool,bool)
 setLiteral func()(any,bool)
 setKnown func(any)bool
 same func(any,any)(bool,bool)
 seqModule,seqVarargs func()bool
}
func(w *sourceActualRecorderWitness)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.leftModule!=nil&&w.leftClass!=nil&&w.class!=nil&&w.defaultDemand!=nil&&w.mapModule!=nil&&w.mapVarargs!=nil&&w.mapIterator!=nil&&w.setLiteral!=nil&&w.setKnown!=nil&&w.same!=nil&&w.seqModule!=nil&&w.seqVarargs!=nil}
type sourceActualRecorderLeft struct{data *FunctionData;prefix *sourceFunctionDataPrefix}
type sourceActualRecorderOwner struct{
 self *ActualFunctionRecorder;w *sourceActualRecorderWitness;data *sourceActualRecorderLeft
 locToSnaps,fappToSnaps scala21318treeseqmap.SourceValueTreeSeqMap
 sets [8]any
 depth int32
 context sourcewriterlist.List[ExpContext]
}
func sourceActualRecorderKnown(x *ActualFunctionRecorder)bool{
 if x==nil||x.sourceActualRecorder==nil{return false}
 o:=x.sourceActualRecorder
 if o.self!=x||!o.w.known()||o.data==nil||o.data.data==nil||o.data.prefix==nil||o.data.data.sourceFunctionPrefix!=o.data.prefix||o.data.prefix.self!=o.data.data||!o.locToSnaps.Known()||!o.fappToSnaps.Known()||o.depth!=0||!o.context.Known()||!o.context.IsEmpty(){return false}
 for _,s:=range o.sets{if s==nil||!o.w.setKnown(s){return false};same,k:=o.w.same(o.sets[0],s);if !k||!same{return false}}
 return true
}
func(x *ActualFunctionRecorder)requireOrdinaryActualRecorder(){if x.sourceActualRecorder!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source ActualFunctionRecorder raw field/operation held"})}}
func sourceActualRecorderFunction(data *FunctionData,w *sourceActualRecorderWitness)(*ActualFunctionRecorder,bool){
 if !w.known()||!sourceFunctionDataInitialKnown(data)||!w.module()||!w.leftModule()||!w.leftClass(){return nil,false}
 // Original generated companion before independent Left argument.
 left:=&sourceActualRecorderLeft{data:data,prefix:data.sourceFunctionPrefix};o:=&sourceActualRecorderOwner{w:w,data:left}
 // First two defaults are independent Map() literal factories (fresh
 // source TreeSeqMap owners, not canonical Map.empty).
 if !w.defaultDemand(2){return nil,false};var k bool
 o.locToSnaps,k=scala21318treeseqmap.NewSourceValueTreeSeqEmptyLiteral(w.mapModule,w.mapVarargs,w.mapIterator);if !k{return nil,false}
 if !w.defaultDemand(3){return nil,false}
 o.fappToSnaps,k=scala21318treeseqmap.NewSourceValueTreeSeqEmptyLiteral(w.mapModule,w.mapVarargs,w.mapIterator);if !k{return nil,false}
 // Actual InsertionOrderedSet() defaults, not empty accessor. The
 // witnessed concrete builder returns the same canonical empty set
 // across the eight independently typed literal applications.
 for i:=range o.sets{if !w.defaultDemand(i+4){return nil,false};s,k:=w.setLiteral();if !k||s==nil||!w.setKnown(s){return nil,false};o.sets[i]=s}
 if !w.defaultDemand(12){return nil,false};o.depth=0
 if !w.defaultDemand(13)||!w.seqModule()||!w.seqVarargs(){return nil,false}
 o.context=sourcewriterlist.Nil[ExpContext]()
 if !w.class(){return nil,false};x:=&ActualFunctionRecorder{};o.self=x;x.sourceActualRecorder=o
 return x,sourceActualRecorderKnown(x)
}
