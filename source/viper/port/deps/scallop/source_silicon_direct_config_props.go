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
// Scallop 4.0.4 CliOptions.scala PropertyOption109–132
// SHA256 46ec554c98ce7f0b081c9989d128a7e422432fb1c0b25b52e07baa3772f7fd5c;
// ScallopConfBase.scala340–367 props, SHA256
// 0c5bc6a68302b6b4cfa096de46d9ac40d497636c96320d097afce6d0842b07ac;
// LazyMap.scala1–12 SHA256
// af19dac60f9d5d9b56406c023bb9bc17847a5f5bf211f6195139a5ac3f0f49ab.
// Concrete selected String logger property only. Help/rendering, generic
// lazy map operations, parser behavior and physical effects remain held.
package scallop

import (
    "unicode/utf8"

    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/viper/deps/sourceoption"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/rt"
)

type sourceSiliconStringPropertyMap = scalachamp.Map[string,string]

type sourceSiliconStringPropertyOption struct {
    self *sourceSiliconStringPropertyOption
    name string
    short uint16
    descr string
    converter *sourceScallopConverter[sourceSiliconStringPropertyMap]
    keyName,valueName string
    hidden bool
}

func (d *sourceSiliconStringPropertyOption) sourceCliDescriptorKnown() bool {
    return d!=nil && d.self==d && d.short=='L' && d.name=="L" &&
        utf8.ValidString(d.descr) && utf8.ValidString(d.keyName) &&
        utf8.ValidString(d.valueName) && d.converter.known()
}
func (d *sourceSiliconStringPropertyOption) nameValue() string { return d.name }
func (*sourceSiliconStringPropertyOption) positional() bool { return false }
func (*sourceSiliconStringPropertyOption) longNames() sourcewriterlist.List[string] {
    return sourcewriterlist.Nil[string]()
}
func (d *sourceSiliconStringPropertyOption) shortNames() (sourcewriterlist.List[uint16],bool) {
    if !d.sourceCliDescriptorKnown() { return sourcewriterlist.List[uint16]{},false }
    return sourcewriterlist.Literal(d.short),true
}
func (d *sourceSiliconStringPropertyOption) requiredShortNames() sourcewriterlist.List[uint16] {
    return sourcewriterlist.Literal(d.short)
}
func (*sourceSiliconStringPropertyOption) requiredValue() bool { return false }
func (d *sourceSiliconStringPropertyOption) argumentType() *sourceScallopArgType {
    return d.converter.argType
}
func (d *sourceSiliconStringPropertyOption) explicitShort() sourceoption.Option[uint16] {
    return sourceoption.Some(d.short)
}
func (d *sourceSiliconStringPropertyOption) parseErased(args sourceScallopCallList) (sourceScallopErasedParseResult,bool) {
    if !d.sourceCliDescriptorKnown() { return nil,false }
    result,known:=d.converter.parseCached(args)
    if !known { return nil,false }
    return result,true
}
func (d *sourceSiliconStringPropertyOption) validateErased(any) (bool,bool) {
    if !d.sourceCliDescriptorKnown() { return false,false }
    // Original PropertyOption.validator = (a) => true.
    return true,true
}
func (d *sourceSiliconStringPropertyOption) defaultErased() (sourceoption.Option[any],bool) {
    if !d.sourceCliDescriptorKnown() { return sourceoption.Option[any]{},false }
    // Original default is fresh Some(Map()). The selected existing Map
    // factory represents the empty value, not its physical JVM identity.
    keys,known:=sourceScallopStringOps()
    if !known { return sourceoption.Option[any]{},false }
    ops,known:=scalachamp.NewMapOps(keys,func(string,string)(bool,bool){return false,false})
    if !known { return sourceoption.Option[any]{},false }
    empty,known:=scalachamp.EmptyMap(ops,scalachamp.SmallMapFactory)
    if !known { return sourceoption.Option[any]{},false }
    return sourceoption.CovariantView[sourceSiliconStringPropertyMap,any](sourceoption.Some(empty))
}

// Actual selected LazyMap retains cliOption Some(optionDescriptor).
// The under expression is demanded only by a represented Get.
type SourceSiliconStringPropertyLazyMap struct {
    self *SourceSiliconStringPropertyLazyMap
    descriptor sourceoption.Option[sourceCliDescriptor]
    owner *sourceScallopConfig
    under func()(sourceSiliconStringPropertyMap,bool)
    m rt.Lazy[sourceSiliconStringPropertyMap]
}

func (m *SourceSiliconStringPropertyLazyMap) Get(key string) (sourceoption.Option[string],bool) {
    if m==nil || m.self!=m || m.owner==nil || !m.descriptor.Known() ||
        !m.descriptor.IsDefined() || !m.descriptor.Get().sourceCliDescriptorKnown() ||
        m.under==nil || !utf8.ValidString(key) {
        return sourceoption.Option[string]{},false
    }
    value,known:=m.m.GetQualified(m.under,func(v sourceSiliconStringPropertyMap)bool{return v.Valid()})
    if !known { return sourceoption.Option[string]{},false }
    result,found,known:=value.Get(key)
    if !known { return sourceoption.Option[string]{},false }
    if !found { return sourceoption.None[string](),true }
    return sourceoption.Some(result),true
}

// Original props[String]('L', descr, keyName, valueName), group=null and
// hidden=false, with original retained module stringPropsConverter.
// Source descriptor append precedes allocation of the actual lazy wrapper.
func (r *SourceScallopRoot) SourceSiliconStringPropsL(descr,keyName,valueName string) (*SourceSiliconStringPropertyLazyMap,bool) {
    if !r.Known() || !utf8.ValidString(descr) || !utf8.ValidString(keyName) ||
        !utf8.ValidString(valueName) { return nil,false }
    conv,known:=r.StringPropsConverter()
    if !known { return nil,false }
    d:=&sourceSiliconStringPropertyOption{name:"L",short:'L',descr:descr,
        converter:conv,keyName:keyName,valueName:valueName,hidden:false}
    d.self=d
    if !r.config.appendOption(d) { return nil,false }
    owner:=r.config
    m:=&SourceSiliconStringPropertyLazyMap{
        descriptor:sourceoption.Some[sourceCliDescriptor](d),
        owner:owner,
        under:func()(sourceSiliconStringPropertyMap,bool){
            // Original assertVerified, rootConfig.builder.apply and
            // getPrefixedName(name.toString) for actual root no-prefix.
            if !owner.known() || !owner.verified { return sourceSiliconStringPropertyMap{},false }
            erased,known:=owner.builder.getSelected(d.name)
            if !known || erased.IsEmpty() { return sourceSiliconStringPropertyMap{},false }
            typed,known:=sourceoption.NarrowView[any,sourceSiliconStringPropertyMap](erased)
            if !known || typed.IsEmpty() { return sourceSiliconStringPropertyMap{},false }
            value:=typed.Get()
            return value,value.Valid()
        },
    }
    m.self=m
    return m,true
}
