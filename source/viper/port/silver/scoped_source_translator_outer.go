// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Translator.scala35–77 actual complete selected source declarations,
// signatures, full Program, ImpureAssume and original final visitor.
// Selected ForPerm/Trigger cases; wider source branches still held.
package silver
import "gobra-direct/viper/deps/sourceoption"
func(x *Translator)sourceTranslateOuter()(sourceoption.Option[*Program],bool){
    no:=sourceoption.None[*Program]()
    if !sourceTranslatorMembersKnown(x){return no,false}
    declarations,known:=sourceTranslatorDeclarationLists(x.program);if !known{return no,false}
    if !x.sourceTranslatorSignatures(declarations){return no,false}
    translated,known:=x.sourceTranslatorFullProgram(declarations);if !known{return no,false}
    // Actual Program constructor before original ImpureAssumeRewriter.
    final:=ImpureAssumeRewriter.RewriteAssumes(translated)
    if _,known:=ScopedSourceProgramFieldsOf(final);!known{return no,false}
    _,known=sourceTranslatorFinalDeepCollect(final,func(n Node)(bool,bool){
        // Original restricted current PF, after complete child map.
        switch node:=n.(type){
        case *ForPerm:
            if !Consistency.sourceCheckForPermArguments(node,final){return false,false}
            return true,true
        case *Trigger:
            if !Consistency.sourceCheckTriggers(node,final){return false,false}
            return true,true
        default:return false,true
        }
    });if !known{return no,false}
    empty,known:=Consistency.sourceMessagesEmpty();if !known{return no,false}
    if empty{return sourceoption.Some(final),true}
    return no,true
}
