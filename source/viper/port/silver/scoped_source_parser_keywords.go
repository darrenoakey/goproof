// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original FastParser.scala376 actual source union and strict Set.map
// retained in the original per-parser keywords lazy.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/rt")
var sourceParserAllKeywordLaw rt.Lazy[*scalachamp.Ops[PKeyword]]
func sourceParserAllKeywordOps()(*scalachamp.Ops[PKeyword],bool){
 return sourceParserAllKeywordLaw.GetQualified(func()(*scalachamp.Ops[PKeyword],bool){
  // Technical case-object tag admission only, not a source collection.
  tag:=func(k PKeyword)(string,bool){if s,known:=sourcePluginKeywordTag(k);known{return s,true};for _,v:=range sourceBasicKeywordArguments(){if k==v.value{return v.tag,true}};return "",false}
  same:=func(a,b PKeyword)(bool,bool){_,ak:=tag(a);_,bk:=tag(b);return a==b,ak&&bk}
  return scalachamp.NewOps(func(k PKeyword)(uint32,bool){v,known:=tag(k);if !known{return 0,false};return scalavalue.ScalaCaseClassValueHash(v)},same,same)
 },func(x *scalachamp.Ops[PKeyword])bool{return x!=nil})
}
func sourceParserKeywords(b *FastParserBase)(scalachamp.Set[string],bool){
 var no scalachamp.Set[string]
 if b==nil||!b.sourceParserMode{return no,false}
 fp,ok:=b.Self().(*FastParser);if !ok||fp==nil||fp.Base()!=b{return no,false}
 _,known:=b.keywords_.GetQualified(func()(rt.Set[string],bool){
  basic:=sourceActualBasicKeywords()
  ext,known:=sourceParserExtensionOf(fp);if !known{return rt.Set[string]{},false}
  union,_,known:=scalachamp.Concat(basic,ext.keywords);if !known{return rt.Set[string]{},false}
  ops,known:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,SourceCauseStringEqual,func(a,b string)(bool,bool){return false,false});if !known{return rt.Set[string]{},false}
  builder,known:=scalachamp.NewBuilder(ops,union.Factory());if !known{return rt.Set[string]{},false}
  if !union.Each(func(k PKeyword)bool{return builder.Add(k.Keyword())}){return rt.Set[string]{},false}
  actual:=builder.Result()
  var raw []string
  if !actual.Each(func(n string)bool{raw=append(raw,n);return true}){return rt.Set[string]{},false}
  b.sourceKeywords=actual
  return rt.SetOf(raw...),true
 },func(raw rt.Set[string])bool{
  if !b.sourceKeywords.Valid()||b.sourceKeywords.Len()!=raw.Len(){return false}
  return b.sourceKeywords.Each(func(n string)bool{return raw.Contains(n)})
 })
 if !known{return no,false}
 return b.sourceKeywords,true
}
func sourceParserKeywordContains(b *FastParserBase,n string)(bool,bool){
 actual,known:=sourceParserKeywords(b);if !known{return false,false}
 return actual.Contains(n)
}
