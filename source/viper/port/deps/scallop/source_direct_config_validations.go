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
// Scallop 4.0.4 generated ScallopConfValidations.scala SHA256
// 84b5e1e1ff0e742417b519b09743753f669762aa3956d934d6c208d7ef204351
// validate1 (13–22), validateOpt1/3 (344–366); ScallopConfBase.scala
// a011b945 blob ee78ee4e addValidation/allDefinedOrUndefined.
// Actual selected root registration only, no validation execution.
package scallop

import (
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
)

func SourceScallopValidateOpt1[A any](r *SourceScallopRoot,first *SourceScallopOption[A],fn func(sourceoption.Option[A])(*SourceScallopValidationResult,bool)) bool {
    if !r.Known() || !first.known() || fn==nil { return false }
    callback:=sourceScallopValidation(func()*sourceScallopValidationResult{
        a,known:=first.ToOption()
        if !known { return nil }
        result,known:=fn(a)
        if !known { return nil }
        return result
    })
    // Original addValidation appends a by-name closure, not evaluation.
    r.config.validations=sourcewriterlist.AppendOne(r.config.validations,callback)
    return true
}

func SourceScallopValidateOpt3[A,B,C any](r *SourceScallopRoot,first *SourceScallopOption[A],second *SourceScallopOption[B],third *SourceScallopOption[C],fn func(sourceoption.Option[A],sourceoption.Option[B],sourceoption.Option[C])(*SourceScallopValidationResult,bool)) bool {
    if !r.Known() || !first.known() || !second.known() || !third.known() || fn==nil {
        return false
    }
    callback:=sourceScallopValidation(func()*sourceScallopValidationResult{
        a,known:=first.ToOption()
        if !known { return nil }
        b,known:=second.ToOption()
        if !known { return nil }
        c,known:=third.ToOption()
        if !known { return nil }
        result,known:=fn(a,b,c)
        if !known { return nil }
        return result
    })
    r.config.validations=sourcewriterlist.AppendOne(r.config.validations,callback)
    return true
}

func SourceScallopValidate1[A any](r *SourceScallopRoot,first *SourceScallopOption[A],fn func(A)(*SourceScallopValidationResult,bool)) bool {
    if !r.Known() || !first.known() || fn==nil { return false }
    // Generated validate(o1) registers allDefinedOrUndefined(o1)
    // FIRST. Original single-element count always 0 or 1, but
    // still independently demands o1.toOption when run.
    coDependency:=sourceScallopValidation(func()*sourceScallopValidationResult{
        a,known:=first.ToOption()
        if !known || !a.Known() { return nil }
        count:=0
        if a.IsDefined() { count++ }
        if count!=0 && count!=1 { return nil } // impossible selected size
        return SourceScallopValidationRight()
    })
    r.config.validations=sourcewriterlist.AppendOne(r.config.validations,coDependency)

    callback:=sourceScallopValidation(func()*sourceScallopValidationResult{
        // Original complete List(o1.toOption).forall(_.isDefined).
        // For the selected one-element list no callback is demanded
        // for a missing argument; for Some, o1() is a new demand.
        a,known:=first.ToOption()
        if !known || !a.Known() { return nil }
        if a.IsEmpty() { return SourceScallopValidationRight() }
        value,known:=first.Apply()
        if !known { return nil }
        result,known:=fn(value)
        if !known { return nil }
        return result
    })
    r.config.validations=sourcewriterlist.AppendOne(r.config.validations,callback)
    return true
}
