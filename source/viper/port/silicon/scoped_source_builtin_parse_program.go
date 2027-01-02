// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2019 ETH Zurich.
// Original BuiltinDomainsContributor.parseProgramFromUrl selected
// normal path, with actual external source/parser witnesses.
package silicon
import("gobra-direct/viper/deps/sourceoption";"gobra-direct/viper/silver")
type sourceBuiltinParseProgramEffects struct{
    self *sourceBuiltinParseProgramEffects
    pathsModule func()bool
    pathFromResource func(any)(any,bool)
    sourceModule func()bool
    sourceFromURL func(any)(any,bool)
    sourceMKString func(any)(string,bool)
    sourceClose func(any)bool
    fastParserClass func()bool
    newFastParser func()(*silver.FastParser,bool)
    parse func(*silver.FastParser,string,any)(*silver.PProgram,bool)
    errorsEmpty func(*silver.PProgram)(bool,bool)
    resolverModule func()bool
    resolverApply func(*silver.PProgram)(*silver.Resolver,bool)
    resolverRun func(*silver.Resolver,bool)(sourceoption.Option[*silver.PProgram],bool)
    translatorModule func()bool
    translatorApply func(*silver.PProgram,bool)(*silver.Translator,bool)
    translate func(*silver.Translator)(sourceoption.Option[*silver.Program],bool)
}
func(w *sourceBuiltinParseProgramEffects)known()bool{return w!=nil&&w.self==w&&w.pathsModule!=nil&&w.pathFromResource!=nil&&w.sourceModule!=nil&&w.sourceFromURL!=nil&&w.sourceMKString!=nil&&w.sourceClose!=nil&&w.fastParserClass!=nil&&w.newFastParser!=nil&&w.parse!=nil&&w.errorsEmpty!=nil&&w.resolverModule!=nil&&w.resolverApply!=nil&&w.resolverRun!=nil&&w.translatorModule!=nil&&w.translatorApply!=nil&&w.translate!=nil}
func sourceBuiltinParseProgram(url any,attach bool,w *sourceBuiltinParseProgramEffects)(*silver.Program,bool){
    if !w.known()||url==nil{return nil,false}
    // Original actual Paths module/fromPath before Source module and
    // sourceFromURL outside try. Selected normal effect path only.
    if !w.pathsModule(){return nil,false};path,k:=w.pathFromResource(url);if !k||path==nil{return nil,false}
    if !w.sourceModule(){return nil,false};source,k:=w.sourceFromURL(url);if !k||source==nil{return nil,false}
    var content string;known:=false;closed:=false
    // Original try source.mkString finally close. Technical refusal
    // still closes successfully opened own source; original exception
    // rewriting and Throwable paths separately held.
    func(){defer func(){closed=w.sourceClose(source)}();content,known=w.sourceMKString(source)}()
    if !known||!closed{return nil,false}
    if !w.fastParserClass(){return nil,false};fp,k:=w.newFastParser();if !k||fp==nil{return nil,false}
    parsed,k:=w.parse(fp,content,path);if !k||parsed==nil{return nil,false}
    empty,k:=w.errorsEmpty(parsed);if !k||!empty{return nil,false}
    // Original assert by-name message skipped on success; independent
    // Resolver companion, apply, run(false), Option.get.
    if !w.resolverModule(){return nil,false};resolver,k:=w.resolverApply(parsed);if !k||resolver==nil{return nil,false}
    resolved,k:=w.resolverRun(resolver,false);if !k||!resolved.Known()||resolved.IsEmpty(){return nil,false}
    actual:=resolved.Get();if actual==nil{return nil,false}
    if !w.translatorModule(){return nil,false};translator,k:=w.translatorApply(actual,attach);if !k||translator==nil{return nil,false}
    translated,k:=w.translate(translator);if !k||!translated.Known()||translated.IsEmpty(){return nil,false}
    result:=translated.Get();_,k=silver.ScopedSourceProgramFieldsOf(result);return result,k
}
