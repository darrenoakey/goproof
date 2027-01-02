// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original FunctionData class constructor through valFormalResultExp.
// Technical unpublished continuation: remaining eager fields must complete
// before any selected FunctionData result can be returned to a caller.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/rt";"gobra-direct/viper/deps/sourcewriterlist";"gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/deps/scallop";"gobra-direct/viper/deps/scala21318treeseqmap")
type sourceFunctionDataPrefixEffects struct{
 self *sourceFunctionDataPrefixEffects
 recorder *sourceRecorderHandlerEmptyWitness
 symbol *sourceSymbolFunctionEffects
 encoding *DefaultFunctionEncoding
 versions *sourceFunctionSupporterEffects
 formals *sourceFunctionDataFormalEffects
 knownQuantifiedFields func(any)bool
 knownTranslator func(*HeapAccessReplacingExpressionTranslator)bool
 config func()(*Config,bool)
 enableDebugging func(*Config)(*scallop.SourceScallopOption[bool],bool)
}
func(w *sourceFunctionDataPrefixEffects)known()bool{
 return w!=nil&&w.self==w&&w.recorder.known()&&w.symbol!=nil&&w.symbol.known(w.symbol.converter)&&sourceDefaultFunctionEncodingKnown(w.encoding)&&w.versions.known()&&w.formals.known()&&w.formals.symbolConverter==w.symbol.converter&&w.formals.sorts==w.symbol.sorts&&w.knownQuantifiedFields!=nil&&w.knownTranslator!=nil&&w.config!=nil&&w.enableDebugging!=nil
}
type sourceFunctionDataPrefix struct{
 self *FunctionData;effects *sourceFunctionDataPrefixEffects
 quantifiedFields any
 predicateData func(*silver.Predicate)(*PredicateData,bool)
 logger rt.Lazy[Logger] // actual inherited LazyLogging, untouched in prefix
 function,limited,precondition *HeapDepFun
 stateless *Fun
 stateArgs sourcewriterlist.List[*Var]
 formalArgs scala21318treeseqmap.SourceTypedTreeSeqMap[silver.AbstractLocalVar,*Var]
 formalResult *Var
 valFormalResultExp sourceoption.Option[*silver.LocalVarWithVersion]
 arguments *sourceFunctionDataArguments
 applications *sourceFunctionDataApplications
 analysis *sourceFunctionDataAnalysis
 metadata *sourceFunctionDataAxiomMetadata
 axioms *sourceFunctionDataEagerAxioms
}
func sourceNewFunctionDataPrefix(programFunction *silver.Function,height int32,quantifiedFields any,program *silver.Program,translator *HeapAccessReplacingExpressionTranslator,predicateData func(*silver.Predicate)(*PredicateData,bool),config *Config,reporter silver.Reporter,w *sourceFunctionDataPrefixEffects)(*sourceFunctionDataPrefix,bool){
 if !w.known()||programFunction==nil||predicateData==nil||quantifiedFields==nil||!w.knownQuantifiedFields(quantifiedFields)||translator==nil||!w.knownTranslator(translator){return nil,false}
 if _,k:=silver.ScopedSourceProgramFieldsOf(program);!k{return nil,false};if _,k:=silver.ScopedSourceSiliconFunctionFormals(programFunction);!k{return nil,false}
 // Original primary fields and actual curried second-list values; opaque
 // source-only quantifiedFields/predicateData remain retained in source owner.
 x:=&FunctionData{programFunction:programFunction,height:int(height),program:program,symbolConverter:w.symbol.converter,expressionTranslatorField:translator,identifierFactory:w.formals.identifierFactory,functionEncoding:w.encoding,config:config,reporter:reporter}
 o:=&sourceFunctionDataPrefix{self:x,effects:w,quantifiedFields:quantifiedFields,predicateData:predicateData};x.sourceFunctionPrefix=o
 // LazyLogging logger remains uninitialized; actual FunctionRecorderHandler
 // inherited eager fields execute before concrete first class-body field.
 if !sourceInitFunctionRecorderHandler(&x.FunctionRecorderHandlerBase,x,w.recorder){return nil,false}
 f,k:=sourceSymbolConverterToFunction(w.symbol.converter,programFunction,program,w.symbol);if !k{return nil,false};o.function=f
 state,k:=sourceDefaultFunctionStateArgs(w.encoding,programFunction,program,w.formals.identifierFactory);if !k{return nil,false};o.stateArgs=state
 supporter,k:=sourceFunctionSupporterModule(w.versions);if !k{return nil,false};o.limited,k=sourceFunctionSupporterLimited(supporter,f,w.versions);if !k{return nil,false}
 supporter,k=sourceFunctionSupporterModule(w.versions);if !k{return nil,false};n:=int32(state.Len());o.stateless,k=sourceFunctionSupporterStateless(supporter,f,n,w.versions);if !k{return nil,false}
 supporter,k=sourceFunctionSupporterModule(w.versions);if !k{return nil,false};o.precondition,k=sourceFunctionSupporterPrecondition(supporter,f,w.versions);if !k{return nil,false}
 o.formalArgs,k=sourceFunctionDataFormalArgs(programFunction,w.formals);if !k{return nil,false}
 o.formalResult,k=sourceFunctionDataFormalResult(programFunction,w.formals);if !k{return nil,false}
 // Original Option.when current Config.debugging; selected false leaves
 // simplifyVariableName and independent Result.typ demand untouched.
 current,k:=w.config();if !k||current==nil{return nil,false};opt,k:=w.enableDebugging(current);if !k||opt==nil{return nil,false};debug,k:=opt.ToOption();if !k||debug.IsEmpty()||debug.Get(){return nil,false}
 o.valFormalResultExp=sourceoption.None[*silver.LocalVarWithVersion]()
 return o,sourceFunctionDataPrefixKnown(o)
}
func sourceFunctionDataPrefixKnown(o *sourceFunctionDataPrefix)bool{
 if o==nil||o.self==nil||o.self.sourceFunctionPrefix!=o||!o.effects.known()||!sourceRecorderHandlerInitiallyKnown(&o.self.FunctionRecorderHandlerBase,o.self)||o.quantifiedFields==nil||!o.effects.knownQuantifiedFields(o.quantifiedFields)||o.predicateData==nil||!o.effects.knownTranslator(o.self.expressionTranslatorField){return false}
 x,w:=o.self,o.effects
 if x.programFunction==nil||x.program==nil||x.symbolConverter!=w.symbol.converter||x.identifierFactory!=w.formals.identifierFactory||x.functionEncoding!=w.encoding||!o.stateArgs.Known()||!sourcewriterlist.Forall(o.stateArgs,sourceVarKnown)||!o.formalArgs.Known()||!sourceVarKnown(o.formalResult)||!o.valFormalResultExp.Known()||!o.valFormalResultExp.IsEmpty(){return false}
 return sourceOtherFunKnown(o.function)&&sourceOtherFunKnown(o.limited)&&sourceFunKnown(o.stateless)&&sourceOtherFunKnown(o.precondition)
}
func(x *FunctionData)requireOrdinaryFunctionData(){if x.sourceFunctionPrefix!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source FunctionData incomplete/native entry held"})}}
