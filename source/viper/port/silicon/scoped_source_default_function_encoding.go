// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silicon
import("gobra-direct/viper/silver";"gobra-direct/viper/deps/sourcewriterlist")
type sourceDefaultFunctionEncodingOwner struct{self *DefaultFunctionEncoding;base *FunctionEncodingBase;predef *sourcePredefWitness;supporter *sourceFunctionsSupporterWitness}
func sourceNewDefaultFunctionEncoding(predef *sourcePredefWitness,supporter *sourceFunctionsSupporterWitness)(*DefaultFunctionEncoding,bool){
 if !predef.known()||supporter==nil||supporter.self!=supporter||supporter.predef!=predef||supporter.seqModule==nil||supporter.seqVarargs==nil{return nil,false};x:=&DefaultFunctionEncoding{};x.InitSelf(x);x.sourceDefaultEncoding=&sourceDefaultFunctionEncodingOwner{x,&x.FunctionEncodingBase,predef,supporter};return x,true
}
func sourceDefaultFunctionEncodingKnown(x *DefaultFunctionEncoding)bool{return x!=nil&&x.Self()==x&&x.sourceDefaultEncoding!=nil&&x.sourceDefaultEncoding.self==x&&x.sourceDefaultEncoding.base==&x.FunctionEncodingBase&&x.sourceDefaultEncoding.predef.known()&&x.sourceDefaultEncoding.supporter!=nil&&x.sourceDefaultEncoding.supporter.self==x.sourceDefaultEncoding.supporter&&x.sourceDefaultEncoding.supporter.predef==x.sourceDefaultEncoding.predef&&x.sourceDefaultEncoding.supporter.seqModule!=nil&&x.sourceDefaultEncoding.supporter.seqVarargs!=nil}
func sourceDefaultFunctionStateArgs(x *DefaultFunctionEncoding,function *silver.Function,program *silver.Program,identifierFactory IdentifierFactory)(sourcewriterlist.List[*Var],bool){
 if !sourceDefaultFunctionEncodingKnown(x){return sourcewriterlist.List[*Var]{},false}
 // Original stateArgs ignores all three actual arguments.
 module,k:=sourcePredefModule(x.sourceDefaultEncoding.predef);if !k{return sourcewriterlist.List[*Var]{},false}
 return sourcewriterlist.Literal(module.Qs()),true
}
func sourceDefaultFunctionAdaptAxiom(x *DefaultFunctionEncoding,t Term,data *FunctionData)(Term,bool){if !sourceDefaultFunctionEncodingKnown(x){return nil,false};return t,true}
func sourceDefaultFunctionAuxiliaryFunctions(x *DefaultFunctionEncoding,data *FunctionData)(sourcewriterlist.List[*Fun],bool){if !sourceDefaultFunctionEncodingKnown(x)||!x.sourceDefaultEncoding.supporter.seqModule()||!x.sourceDefaultEncoding.supporter.seqVarargs(){return sourcewriterlist.List[*Fun]{},false};return sourcewriterlist.Nil[*Fun](),true}
func sourceDefaultFunctionAuxiliaryAxioms(x *DefaultFunctionEncoding,data *FunctionData)(sourcewriterlist.List[Term],bool){if !sourceDefaultFunctionEncodingKnown(x)||!x.sourceDefaultEncoding.supporter.seqModule()||!x.sourceDefaultEncoding.supporter.seqVarargs(){return sourcewriterlist.List[Term]{},false};return sourcewriterlist.Nil[Term](),true}
func sourceDefaultFunctionDeclsAfterWellDefinedness(x *DefaultFunctionEncoding,data *FunctionData)(sourcewriterlist.List[Decl],bool){if !sourceDefaultFunctionEncodingKnown(x)||!x.sourceDefaultEncoding.supporter.seqModule()||!x.sourceDefaultEncoding.supporter.seqVarargs(){return sourcewriterlist.List[Decl]{},false};return sourcewriterlist.Nil[Decl](),true}
func(b *FunctionEncodingBase)requireOrdinaryDefaultEncoding(){if b.sourceDefaultEncoding!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source DefaultFunctionEncoding native entry held"})}}
