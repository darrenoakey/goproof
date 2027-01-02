// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("strings";"gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourcewritervec")
type sourceAppMembers struct{applicable Applicable;args sourcewriterlist.List[Term]}
type sourceAppOwner struct{self *App;members *sourceAppMembers;sort Sort;stringKnown bool}
type sourceAppFactoryEffects struct{self *sourceAppFactoryEffects;factories *sourceSelectedFactoryWitness;utilsModule,rangeModule,rangeVectorFactory func()bool}
func(w *sourceAppFactoryEffects)known()bool{return w!=nil&&w.self==w&&w.factories.known()&&w.utilsModule!=nil&&w.rangeModule!=nil&&w.rangeVectorFactory!=nil}
func sourceSelectedTermKnown(t Term)bool{switch x:=t.(type){case *Let:return sourceLetKnown(x);case *And:return sourceAndKnown(x);case *Implies:return sourceImpliesKnown(x);case *Combine:return sourceSnapshotCombineKnown(x);case *First,*Second:return sourceSnapshotProjectionKnown(t);case *UnitObjT:return sourceSnapshotUnitKnown(x);case *TrueObjT:return sourceBooleanLiteralKnown(x);case *FalseObjT:return sourceBooleanLiteralKnown(x);case *BuiltinEquals:return sourceBuiltinEqualsKnown(x);case *CustomEquals:return sourceCustomEqualsKnown(x);case *Var:return sourceVarKnown(x);case *IntLiteral:return sourceIntLiteralKnown(x);case *App:return sourceAppKnown(x)};return false}
func sourceSelectedTermString(t Term)(string,bool){switch x:=t.(type){case *Let:return sourceLetString(x);case *And:return sourceAndString(x);case *Implies:return sourceImpliesString(x);case *Combine:return sourceSnapshotCombineString(x);case *First,*Second:return sourceSnapshotProjectionString(t);case *UnitObjT:return sourceSnapshotUnitString(x);case *TrueObjT:return sourceBooleanLiteralString(x);case *FalseObjT:return sourceBooleanLiteralString(x);case *BuiltinEquals:return sourceBuiltinEqualsString(x);case *CustomEquals:return sourceCustomEqualsString(x);case *Var:return sourceVarString(x);case *IntLiteral:return sourceIntLiteralString(x);case *App:return sourceAppString(x)};return "",false}
type sourceAppSortIndexTriple struct{index int32;sort Sort;term Term}
type sourceAppIndexRange struct{start,end,step,last int32;empty bool}
type sourceAppIndexIterator struct{next,last,step int32;more bool}
func(i *sourceAppIndexIterator)hasNext()bool{return i.more}
func(i *sourceAppIndexIterator)nextInt()(int32,bool){if !i.more{return 0,false};v:=i.next;i.more=v!=i.last;i.next=v+i.step;return v,true}
func sourceAppAssertExpectedSorts(f Function,args sourcewriterlist.List[Term],w *sourceAppFactoryEffects)bool{
 if !w.utilsModule(){return false}
 family,k:=sourceFunctionArgumentOwner(f);if !k||!args.Known(){return false}
 if family.len()!=args.Len(){return false} // original assertion failure diagnostics held
 // Original args.indices Range(0,length), then compiler groups two
 // consecutive value definitions into one complete Range.map tuple stage.
 if !w.rangeModule(){return false};length:=args.Len();if length>32{return false}
 r:=&sourceAppIndexRange{start:0,end:int32(length),step:1,last:int32(length)-1,empty:length==0}
 if !w.rangeVectorFactory(){return false};canonical:=sourcewritervec.EmptySourceVector[*sourceAppSortIndexTriple]()
 builder:=make([]*sourceAppSortIndexTriple,0) // selected logical Vector builder before iterator
 it:=&sourceAppIndexIterator{next:r.start,last:r.last,step:r.step,more:!r.empty}
 for it.hasNext(){
  i,k:=it.nextInt();if !k{return false}
  family,k:=sourceFunctionArgumentOwner(f);if !k{return false}
  var s Sort
  if family.args.Known(){s,k=sourcewriterlist.At(family.args,int(i));if !k{return false}}else{s=family.vector.At(int(i))}
  term,k:=sourcewriterlist.At(args,int(i));if !k||!sourceSelectedTermKnown(term){return false}
  builder=append(builder,&sourceAppSortIndexTriple{i,s,term})
 }
 triples,k:=sourcewritervec.BuildFrom(canonical,builder);if !k{return false}
 // Original complete actual Vector of triples before foreach and
 // each assert stable left Sort equality against independently demanded term.sort.
 for i:=0;i<triples.Len();i++{p:=triples.At(i);same,k:=sourceSortEqual(p.sort,p.term.Sort());if !k||!same{return false}}
 return true
}
func sourceActualCreateApp(m *sourceAppMembers,w *sourceAppFactoryEffects)(*App,bool){
 if m==nil||!w.known()||!m.args.Known()||!sourcewriterlist.Forall(m.args,sourceSelectedTermKnown){return nil,false}
 f,k:=m.applicable.(Function);if !k{return nil,false};if _,k:=sourceFunctionArgumentOwner(f);!k{return nil,false}
 x:=&App{applicable:m.applicable,args:m.args.Values()};x.InitSelf(x)
 if !sourceAppAssertExpectedSorts(f,m.args,w){return nil,false}
 x.sort=f.ResultSort();members:=&sourceAppMembers{m.applicable,m.args};x.initCF(x,members);x.sourceApp=&sourceAppOwner{self:x,members:members,sort:x.sort};return x,true
}
func sourceAppKnown(x *App)bool{
 if x==nil||x.sourceApp==nil||x.Self()!=x{return false};o:=x.sourceApp
 if o.self!=x||o.members==nil||o.members.applicable!=x.applicable||o.sort!=x.sort||x.CondFlyweight.self!=x||x.CondFlyweight.equalityDefiningMembers!=o.members||!o.members.args.Known()||o.members.args.Len()!=len(x.args)||!sourceSortKnown(o.sort){return false}
 f,k:=x.applicable.(Function);if !k{return false};a,k:=sourceFunctionArgumentOwner(f);if !k||a.result!=o.sort{return false}
 i:=0;return sourcewriterlist.Forall(o.members.args,func(t Term)bool{same:=sourceSelectedTermKnown(t)&&t==x.args[i];i++;return same})
}
func sourceAppApply(module *AppObjT,a Applicable,args sourcewriterlist.List[Term],w *sourceAppFactoryEffects)(*App,bool){
 if !w.known()||!sourceSelectedFactoryKnown(module,w.factories){return nil,false};tuple:=&sourceAppMembers{a,args}
 fly,k:=w.factories.useFlyweight();if !k||fly{return nil,false};return sourceActualCreateApp(tuple,w)
}
func sourceAppString(x *App)(string,bool){
 if !sourceAppKnown(x){return "",false};o:=x.sourceApp
 return x.toString.GetQualified(func()(string,bool){
  empty:=o.members.args.IsEmpty();id,k:=sourceIdentifierStringValue(o.members.applicable.Id());if !k{return "",false}
  if empty{o.stringKnown=true;return id,true}
  var b strings.Builder;b.WriteString(id);b.WriteString("(")
  first:=true;for rest:=o.members.args;!rest.IsEmpty();rest=rest.DropOne(){if !first{b.WriteString(", ")};v,k:=sourceSelectedTermString(rest.Head());if !k{return "",false};b.WriteString(v);first=false}
  b.WriteString(")");o.stringKnown=true;return b.String(),true
 },func(string)bool{return o.stringKnown})
}
func(x *App)requireSourceApp(){if !sourceAppKnown(x){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source App owner unavailable"})}}
func(x *App)requireOrdinaryApp(){if x.sourceApp!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source App native entry held"})}}
func sourceAppNativeInputs(a Applicable,args []Term){sourceTermNativeGuard(a);if f,k:=a.(Function);k&&sourceFunInputMarked(f){panic(silver.SourceAnnotationInfoUnavailable{Stage:"source App native applicable held"})};for _,t:=range args{sourceTermNativeGuard(t)}}
