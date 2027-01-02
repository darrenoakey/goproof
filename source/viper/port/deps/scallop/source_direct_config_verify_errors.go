// Copyright (C) 2012 Platon Pronko and Chris Hodapp
//
// Permission is hereby granted, free of charge, to any person obtaining a copy of
//  this software and associated documentation files (the "Software"), to deal in
//  the Software without restriction, including without limitation the rights to
//  use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies 
// of the Software, and to permit persons to whom the Software is furnished to do
//  so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in all 
// copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR 
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, 
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE 
// UTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY,
// WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN 
// CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
// Scallop 4.0.4 a011b945: Scallop.scala ec23a1c6,
// Exceptions.scala a0fa3b60, ScallopConfBase.scala ee78ee4e.
// Selected source-only typed verifyBuilder exceptions. E is the actual
// source Throwable owner supplied by retained constructor/module witnesses;
// no native error, guessed exception class or collapsed Boolean conversion.
package scallop

import (
    "strings"
    "unicode/utf8"

    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)

// Each callback is the actual original nominal constructor or singleton
// access, including inherited Exception/Throwable construction. A missing
// physical JVM owner remains unqualified. Version is a module getter, not
// a new instance. These functions do not provide Throwable ownership.
type SourceScallopVerifyExceptionConstructors[E any] struct {
    Help func(command string)(E,bool)
    Version func()(E,bool)
    WrongOptionFormat func(optionName,args,msg string)(E,bool)
    RequiredOptionNotFound func(name string)(E,bool)
    ValidationFailure func(message string)(E,bool)
}

func sourceScallopThrown[E any](e E,known bool) (sourceoption.Option[E],bool) {
    if !known { return sourceoption.Option[E]{},false }
    return sourceoption.Some(e),true
}

// Original args.map(_._2.mkString(" ")).mkString(" "). Empty inner
// invocation argument lists still contribute their outer separator.
func sourceScallopVerifyArgumentText(args sourceScallopCallList) (string,bool) {
    if !args.Known() { return "",false }
    var text strings.Builder
    firstCall:=true
    for calls:=args; !calls.IsEmpty(); calls=sourcewriterlist.DropOne(calls) {
        call:=sourcewriterlist.Head(calls)
        if !call.known() { return "",false }
        if !firstCall { text.WriteString(" ") }
        firstCall=false
        firstArg:=true
        for xs:=call.args; !xs.IsEmpty(); xs=sourcewriterlist.DropOne(xs) {
            value:=sourcewriterlist.Head(xs)
            if !utf8.ValidString(value) { return "",false }
            if !firstArg { text.WriteString(" ") }
            firstArg=false
            text.WriteString(value)
        }
    }
    return text.String(),true
}

// Original Scallop.verify's opts foreach body. Only actual known Left,
// required absence and actual false validator construct the exceptions.
// Unqualified parse/default/lookup effects never become source exceptions.
func sourceScallopVerifyOptionTyped[E any](b *sourceScallopBuilder,o sourceScallopDescriptor,w SourceScallopVerifyExceptionConstructors[E]) (sourceoption.Option[E],bool) {
    unknown:=sourceoption.Option[E]{}
    if !b.known() || o==nil || !o.sourceCliDescriptorKnown() { return unknown,false }
    args,known:=b.optionCalls(o)
    if !known { return unknown,false }
    result,known:=o.parseErased(args)
    if !known || result==nil { return unknown,false }
    if !result.isRight() {
        msg,known:=result.leftMessage()
        if !known { return unknown,false }
        name:=o.nameValue()
        argumentText,known:=sourceScallopVerifyArgumentText(args)
        if !known || w.WrongOptionFormat==nil { return unknown,false }
        return sourceScallopThrown(w.WrongOptionFormat(name,argumentText,msg))
    }
    if o.requiredValue() {
        value,known:=result.erasedValue()
        if !known { return unknown,false }
        if !value.IsDefined() {
            defaultValue,known:=o.defaultErased()
            if !known { return unknown,false }
            if !defaultValue.IsDefined() {
                if w.RequiredOptionNotFound==nil { return unknown,false }
                return sourceScallopThrown(w.RequiredOptionNotFound(o.nameValue()))
            }
        }
    }
    value,known:=b.getSelected(o.nameValue())
    if !known { return unknown,false }
    if value.IsDefined() {
        valid,known:=o.validateErased(value.Get())
        if !known { return unknown,false }
        if !valid {
            name:=o.nameValue()
            argumentText,known:=sourceScallopVerifyArgumentText(args)
            if !known || w.ValidationFailure==nil { return unknown,false }
            return sourceScallopThrown(w.ValidationFailure("Validation failure for '"+name+"' option parameters: "+argumentText))
        }
    }
    return sourceoption.None[E](),true
}

// Original root builder order; name clashes, parser exceptions and
// nonempty subcommands still require their own actual typed source owner.
func sourceScallopVerifyBuilderTyped[E any](b *sourceScallopBuilder,flagGetter func()(*sourceScallopConverter[bool],bool),w SourceScallopVerifyExceptionConstructors[E]) (sourceoption.Option[E],bool) {
    unknown:=sourceoption.Option[E]{}
    if !b.known() || flagGetter==nil { return unknown,false }
    if !b.verifyNamesSelected() { return unknown,false }
    help,known:=b.helpOptionSelected(flagGetter)
    if !known { return unknown,false }
    requested,known:=sourceScallopHelpInvocation(b.f.args,help)
    if !known { return unknown,false }
    if requested {
        if w.Help==nil { return unknown,false }
        return sourceScallopThrown(w.Help(""))
    }
    version,known:=b.versionOptionSelected(flagGetter)
    if !known { return unknown,false }
    if version.IsDefined() {
        requested,known=sourceScallopHelpInvocation(b.f.args,version.Get())
        if !known { return unknown,false }
        if requested {
            if w.Version==nil { return unknown,false }
            return sourceScallopThrown(w.Version())
        }
    }
    if _,known=b.parsedValue(sourceScallopParseTailSelected); !known { return unknown,false }
    parsed,known:=b.parsedValue(sourceScallopParseTailSelected)
    if !known || !parsed.subcommand.Known() || parsed.subcommand.IsDefined() { return unknown,false }
    for xs:=b.f.opts; !xs.IsEmpty(); xs=sourcewriterlist.DropOne(xs) {
        thrown,known:=sourceScallopVerifyOptionTyped(b,sourcewriterlist.Head(xs),w)
        if !known || thrown.IsDefined() { return thrown,known }
    }
    return sourceoption.None[E](),true
}

// Original runValidations() foreach, preserving the first Left message
// and no subsequent callback after the actual ValidationFailure.
func sourceScallopRunValidationsTyped[E any](c *sourceScallopConfig,w SourceScallopVerifyExceptionConstructors[E]) (sourceoption.Option[E],bool) {
    unknown:=sourceoption.Option[E]{}
    if !c.known() { return unknown,false }
    for xs:=c.validations; !xs.IsEmpty(); xs=sourcewriterlist.DropOne(xs) {
        f:=sourcewriterlist.Head(xs)
        if f==nil { return unknown,false }
        result:=f()
        if result==nil { return unknown,false }
        if !result.right {
            if w.ValidationFailure==nil { return unknown,false }
            return sourceScallopThrown(w.ValidationFailure(result.message))
        }
    }
    parsed,known:=c.builder.parsedValue(sourceScallopParseTailSelected)
    if !known || !parsed.subcommand.Known() || parsed.subcommand.IsDefined() { return unknown,false }
    return sourceoption.None[E](),true
}

// Original verifyConf precedes verifyBuilder and is outside the latter's
// Exception catch. In verifyBuilder, verified=true before builder.verify,
// then validations. A known Some contains the actual thrown Exception to
// be dispatched to the original subclass onError; a known None means
// normal completion. No catch/dispatch is invented for unqualified exits.
func SourceScallopRootVerifyTyped[E any](r *SourceScallopRoot,wGetter func()(*SourceScallopReflectionWitness,bool),exceptions SourceScallopVerifyExceptionConstructors[E]) (sourceoption.Option[E],bool) {
    unknown:=sourceoption.Option[E]{}
    if !r.Known() || wGetter==nil { return unknown,false }
    c:=r.config
    if !c.verifyConfSelected(func(config *sourceScallopConfig)bool{
        if config!=c { return false }
        w,known:=wGetter()
        if !known || w==nil { return false }
        return config.performExplicitNameGuessing(w)
    }) { return unknown,false }
    c.verified=true
    thrown,known:=sourceScallopVerifyBuilderTyped(c.builder,r.BoolConverter,exceptions)
    if !known || thrown.IsDefined() { return thrown,known }
    return sourceScallopRunValidationsTyped(c,exceptions)
}
