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
// Actual selected Scallop 4.0.4 Exceptions.scala a0fa3b60,
// Util.scala a20e1586 and OpenJDK21+35 Exception.java ae59e9fc.
// Selected inherited Throwable owner c15300ac; physical VM and
// module/class binding witnesses required. No native error substitution.
package silicon

import (
    "unicode/utf8"
    "gobra-direct/viper/deps/scallop"
)

// The actual selected Scala Exception subclasses retain their inherited
// Throwable, with the ScallopException message separate from getMessage.
// Only this original constructor/extractor scope is represented.
type sourceDirectScallopThrowable interface {
    sourceScallopInheritedThrowable() *sourceJavaThrowable
}
type sourceDirectScallopHelp struct {
    inherited *sourceJavaThrowable
    command string
}
func(e *sourceDirectScallopHelp)sourceScallopInheritedThrowable()*sourceJavaThrowable { return e.inherited }
type sourceDirectScallopVersion struct { inherited *sourceJavaThrowable }
func(e *sourceDirectScallopVersion)sourceScallopInheritedThrowable()*sourceJavaThrowable { return e.inherited }
type sourceDirectScallopException struct {
    inherited *sourceJavaThrowable
    message string
}
func(e *sourceDirectScallopException)sourceScallopInheritedThrowable()*sourceJavaThrowable { return e.inherited }
type sourceDirectScallopWrongOptionFormat struct {
    sourceDirectScallopException
    optionName,args,msg string
}
type sourceDirectScallopRequiredOptionNotFound struct {
    sourceDirectScallopException
    name string
}
type sourceDirectScallopValidationFailure struct {
    sourceDirectScallopException
    mess string
}

// Actual subclass/class-specific retained JDK witnesses are mandatory.
// The Version case object retains one owner in the actual selected module
// scope; VersionClass supplies actual module initialization chronology.
type sourceDirectScallopExceptionWitness struct {
    self *sourceDirectScallopExceptionWitness
    helpNative,versionNative,wrongOptionFormatNative,requiredOptionNotFoundNative,validationFailureNative *sourceJavaThrowableNative
    VersionClass func()(first,known bool)
    version *sourceDirectScallopVersion
}

// Retain the supplied actual subclass owners. The witness itself does
// not initialize any original class or construct an exception.
func newSourceDirectScallopExceptionWitness(help,version,wrong,required,validation *sourceJavaThrowableNative,versionClass func()(bool,bool)) *sourceDirectScallopExceptionWitness {
    w:=&sourceDirectScallopExceptionWitness{
        helpNative:help,versionNative:version,wrongOptionFormatNative:wrong,
        requiredOptionNotFoundNative:required,validationFailureNative:validation,VersionClass:versionClass,
    }
    w.self=w
    return w
}

// Original ScallopException(message) extends Exception(message), which
// delegates to Throwable(message). These three source constructors use
// the original Util.format fixed %s templates for represented nonnull
// strings. No host formatter or inferred exception type is involved.
func sourceNewDirectScallopException(n *sourceJavaThrowableNative,message string) (sourceDirectScallopException,bool) {
    if !utf8.ValidString(message) { return sourceDirectScallopException{},false }
    inherited,known:=sourceNewJavaThrowable(n,&message,nil,false)
    if !known { return sourceDirectScallopException{},false }
    return sourceDirectScallopException{inherited:inherited,message:message},true
}

func(w *sourceDirectScallopExceptionWitness) sourceHelp(command string)(sourceDirectScallopThrowable,bool) {
    if w==nil || w.self!=w || !utf8.ValidString(command) { return nil,false }
    // Help extends Exception with the noarg superclass constructor.
    inherited,known:=sourceNewJavaThrowable(w.helpNative,nil,nil,false)
    if !known { return nil,false }
    return &sourceDirectScallopHelp{inherited:inherited,command:command},true
}
func(w *sourceDirectScallopExceptionWitness) sourceVersion()(sourceDirectScallopThrowable,bool) {
    if w==nil || w.self!=w || w.VersionClass==nil { return nil,false }
    first,known:=w.VersionClass()
    if !known { return nil,false }
    if first {
        if w.version!=nil { return nil,false }
        inherited,known:=sourceNewJavaThrowable(w.versionNative,nil,nil,false)
        if !known { return nil,false }
        w.version=&sourceDirectScallopVersion{inherited:inherited}
    }
    if w.version==nil || !w.version.inherited.known() { return nil,false }
    return w.version,true
}
func(w *sourceDirectScallopExceptionWitness) sourceWrongOptionFormat(optionName,args,msg string)(sourceDirectScallopThrowable,bool) {
    if w==nil || w.self!=w || !utf8.ValidString(optionName) || !utf8.ValidString(args) || !utf8.ValidString(msg) { return nil,false }
    e,known:=sourceNewDirectScallopException(w.wrongOptionFormatNative,"Bad arguments for option '"+optionName+"': '"+args+"' - "+msg)
    if !known { return nil,false }
    return &sourceDirectScallopWrongOptionFormat{sourceDirectScallopException:e,optionName:optionName,args:args,msg:msg},true
}
func(w *sourceDirectScallopExceptionWitness) sourceRequiredOptionNotFound(name string)(sourceDirectScallopThrowable,bool) {
    if w==nil || w.self!=w || !utf8.ValidString(name) { return nil,false }
    e,known:=sourceNewDirectScallopException(w.requiredOptionNotFoundNative,"Required option '"+name+"' not found")
    if !known { return nil,false }
    return &sourceDirectScallopRequiredOptionNotFound{sourceDirectScallopException:e,name:name},true
}
func(w *sourceDirectScallopExceptionWitness) sourceValidationFailure(mess string)(sourceDirectScallopThrowable,bool) {
    if w==nil || w.self!=w || !utf8.ValidString(mess) { return nil,false }
    e,known:=sourceNewDirectScallopException(w.validationFailureNative,mess)
    if !known { return nil,false }
    return &sourceDirectScallopValidationFailure{sourceDirectScallopException:e,mess:mess},true
}

// Bind actual constructor demands to the selected generic Scallop lower
// without introducing a deps/scallop -> silicon cycle. This constructs
// only callbacks; no Throwable, Version module or verify invocation.
func(w *sourceDirectScallopExceptionWitness) sourceVerifyConstructors()(scallop.SourceScallopVerifyExceptionConstructors[sourceDirectScallopThrowable],bool) {
    if w==nil || w.self!=w { return scallop.SourceScallopVerifyExceptionConstructors[sourceDirectScallopThrowable]{},false }
    return scallop.SourceScallopVerifyExceptionConstructors[sourceDirectScallopThrowable]{
        Help:w.sourceHelp,Version:w.sourceVersion,WrongOptionFormat:w.sourceWrongOptionFormat,
        RequiredOptionNotFound:w.sourceRequiredOptionNotFound,ValidationFailure:w.sourceValidationFailure,
    },true
}
