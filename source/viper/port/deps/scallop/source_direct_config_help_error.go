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
// Scallop 4.0.4 Scallop.scala ec23a1c6 and ScallopConfBase.scala
// ee78ee4e, original setHelpWidth, printHelp and builder.vers access.
// Actual formatter and stdout providers remain explicit, no output here.
package scallop

import "gobra-direct/viper/deps/sourceoption"

// These aliases identify the actual retained selected builder/formatter,
// not a separate help model or native formatter.
type SourceScallopHelpBuilder = sourceScallopBuilder
type SourceScallopHelpFormatter = sourceScallopHelpFormatter

// SourceScallopRootVersion is the original builder.vers.get demand.
// None.get's actual NoSuchElementException remains outside this scope.
func(r *SourceScallopRoot) SourceScallopRootVersion()(string,bool) {
    if !r.Known() || !r.config.builder.f.vers.IsDefined() { return "",false }
    return r.config.builder.f.vers.Get(),true
}

// Original ScallopConf.helpWidth(w) delegates editBuilder(_.setHelpWidth(w)),
// which copies the actual builder with helpWidth=Some(w).
func(r *SourceScallopRoot) SourceScallopRootHelpWidth(w int32) bool {
    if !r.Known() { return false }
    return r.config.editBuilder(func(b *sourceScallopBuilder)(*sourceScallopBuilder,bool){
        f:=b.f
        f.helpWidth=sourceoption.Some(w)
        return sourceNewScallopBuilder(f)
    })
}

// Original ScallopConf.printHelp() delegates the actual builder.printHelp:
// vers.foreach(println), bann.foreach(println), println(help),
// foot.foreach(println). help is the retained formatter.formatHelp(this,"").
// The caller must provide that actual source formatter service, not a
// replacement rendering. The represented root has no subbuilders/groups.
func(r *SourceScallopRoot) SourceScallopRootPrintHelp(formatHelp func(*SourceScallopHelpFormatter,*SourceScallopHelpBuilder,string)(string,bool),println func(string)bool) bool {
    if !r.Known() { return false }
    b:=r.config.builder
    if b.f.vers.IsDefined() {
        if println==nil || !println(b.f.vers.Get()) { return false }
    }
    if b.f.bann.IsDefined() {
        if println==nil || !println(b.f.bann.Get()) { return false }
    }
    if formatHelp==nil { return false }
    help,known:=formatHelp(b.f.helpFormatter,b,"")
    if !known || println==nil || !println(help) { return false }
    if b.f.foot.IsDefined() {
        if println==nil || !println(b.f.foot.Get()) { return false }
    }
    return true
}
