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
// Scallop 4.0.4 selected actual DefaultConverters/package module,
// retained original Int and string props converter getter identities.
// No fresh converter, no parser/CLI/effect invocation.
package scallop

import "gobra-direct/viper/deps/scalachamp"

func (p *sourceScallopPackageConverters[F,P,U,R]) sourceDirectConfigModuleKnown() bool {
    if p==nil { return false }
    // Same existing published module witness as selectedFlagString.
    value,known:=sourceScallopPackageModuleCell.GetQualified(
        func()(any,bool){return nil,false},
        func(v any)bool{return v==p},
    )
    return known && value==p
}

func (p *sourceScallopPackageConverters[F,P,U,R]) sourceDirectConfigIntConverter() (*sourceScallopConverter[int32],bool) {
    if !p.sourceDirectConfigModuleKnown() || p.trait==nil ||
        p.trait.prefix==nil || p.trait.prefix.prefix==nil ||
        p.trait.prefix.prefix.prefix==nil {
        return nil,false
    }
    conv:=p.trait.prefix.prefix.prefix.intConverter
    if !conv.known() { return nil,false }
    return conv,true
}

func (p *sourceScallopPackageConverters[F,P,U,R]) sourceDirectConfigStringPropsConverter() (*sourceScallopConverter[scalachamp.Map[string,string]],bool) {
    if !p.sourceDirectConfigModuleKnown() || p.trait==nil { return nil,false }
    conv:=p.trait.stringPropsConverter
    if !conv.known() { return nil,false }
    return conv,true
}

// Both getters demand the retained actual module only on the original
// invocation, and use the existing published converter identities.
func (r *SourceScallopRoot) IntConverter() (*SourceScallopConverter[int32],bool) {
    if !r.Known() || r.directConfigIntModule==nil { return nil,false }
    return r.directConfigIntModule()
}

func (r *SourceScallopRoot) StringPropsConverter() (*SourceScallopConverter[scalachamp.Map[string,string]],bool) {
    if !r.Known() || r.directConfigStringPropsModule==nil { return nil,false }
    return r.directConfigStringPropsModule()
}
