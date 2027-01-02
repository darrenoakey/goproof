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
// Scallop 4.0.4 ScallopOption.scala a0c04cf4 selected map/foreach and
// LazyMap.scala actual lazy m.iterator. Scala2.13.18 IterableOnce.scala
// 81e071fe foreach and retained actual immutable map tuple iterator.
// No general map projection, logger effect or native map fallback.
package scallop

import "gobra-direct/viper/deps/scalachamp"

// Original ScallopOption.map delegates the actual existing mapResult,
// retaining fn/name/descriptor/cache occurrence semantics.
func SourceScallopMap[A,B any](option *SourceScallopOption[A],f func(A)(B,bool))(*SourceScallopOption[B],bool) {
    return sourceScallopMap(option,f)
}

// Actual selected logger property LazyMap.iterator = m.iterator;
// inherited foreach traverses the actual iterator. The callback is
// the original case tuple pattern with direct key/value field demands.
func(m *SourceSiliconStringPropertyLazyMap) SourceForeach(f func(string,string)bool) bool {
    if m==nil || m.self!=m || m.owner==nil || !m.descriptor.Known() ||
        !m.descriptor.IsDefined() || !m.descriptor.Get().sourceCliDescriptorKnown() ||
        m.under==nil || f==nil { return false }
    value,known:=m.m.GetQualified(m.under,func(v sourceSiliconStringPropertyMap)bool{return v.Valid()})
    if !known { return false }
    iterator,known:=scalachamp.NewSourceMapPairIterator(value)
    if !known { return false }
    for {
        more,known:=iterator.HasNext()
        if !known { return false }
        if !more { return true }
        pair,known:=iterator.Next()
        if !known || pair==nil || !f(pair.Key,pair.Value) { return false }
    }
}
