// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Source StatsCollector.scala166,217,246–254; actual flatMap→toSet
// and existing.dependencies ++ viperMember.dependencies. Dormant source
// prerequisite; not a shadow of the ordinary ViperMemberEntry field.
package reporting

import (
    "unicode/utf8"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
    vpr "gobra-direct/viper/silver"
)

// One actual future collector owns one immutable Set law domain for
// its dependency Strings. For pure valid String value semantics a
// skipped reference-eq optimization is observationally equivalent:
// the same source String has the same hash and equals itself. Do not
// fabricate JVM String identity from a Go string's address or contents.
type sourceStatsDependencyDomain struct{ops *scalachamp.Ops[string]}
type sourceStatsDependencySet struct{
    domain *sourceStatsDependencyDomain
    values scalachamp.Set[string]
}
func newSourceStatsDependencyDomain()*sourceStatsDependencyDomain{
    ops,known:=scalachamp.NewOps(util.ScalaUTF16StringHash,
        func(a,b string)(bool,bool){
            if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
            return a==b,true
        },
        func(a,b string)(bool,bool){
            if !utf8.ValidString(a)||!utf8.ValidString(b){return false,false}
            return false,true
        })
    if !known{return nil}
    return &sourceStatsDependencyDomain{ops:ops}
}
func (s sourceStatsDependencySet) valid()bool{return s.domain!=nil&&s.domain.ops!=nil&&s.values.Valid()}

// Actual source EdgesImpl.dependencies returns an unsorted Seq, not a
// set. Evaluate that sequence once, then flatMap the existing closed
// vertexToName cases in encounter order, THEN build the source Set.
// No sorting/reconstruction from the ordinary dependency Go map. Full
// recursive Silver dependency traversal parity remains independent.
func (d *sourceStatsDependencyDomain) memberDependencies(member vpr.Member)(sourceStatsDependencySet,bool){
    if d==nil||d.ops==nil{return sourceStatsDependencySet{},false}
    var names []string
    for _,edge:=range vpr.Edges_Dependencies(member){
        if name,ok:=statsVertexName(edge.F2);ok{names=append(names,name)}
    }
    b,known:=scalachamp.NewBuilder(d.ops,scalachamp.SetFactory)
    if !known{return sourceStatsDependencySet{},false}
    for _,name:=range names{
        if !utf8.ValidString(name)||!b.Add(name){return sourceStatsDependencySet{},false}
    }
    return sourceStatsDependencySet{d,b.Result()},true
}

// Actual immutable Set.++ operations; compact/promoted factory and
// original stored hashes govern the builder/concat branches.
func (s sourceStatsDependencySet) concat(other sourceStatsDependencySet)(sourceStatsDependencySet,bool){
    if !s.valid()||!other.valid()||s.domain!=other.domain{return sourceStatsDependencySet{},false}
    result,_,known:=scalachamp.Concat(s.values,other.values)
    if !known{return sourceStatsDependencySet{},false}
    return sourceStatsDependencySet{s.domain,result},true
}
func (s sourceStatsDependencySet) each(f func(string)bool)bool{
    return s.valid()&&f!=nil&&s.values.Each(f)
}

// Closed immutable Set[String] structural law, one collector domain.
// Source HashSet.equals cache/identity shortcuts are observationally
// equivalent for valid immutable Strings; no reference claim.
func (s sourceStatsDependencySet) equal(other sourceStatsDependencySet)(bool,bool){
    if !s.valid()||!other.valid()||s.domain!=other.domain{return false,false}
    if s.values.Len()!=other.values.Len(){return false,true}
    equal,known:=true,true
    s.values.Each(func(name string)bool{
        equal,known=other.values.Contains(name)
        return equal&&known
    })
    return equal,known
}
func (s sourceStatsDependencySet) hash()(uint32,bool){
    if !s.valid(){return 0,false}
    hashes:=make([]uint32,0,s.values.Len())
    if !s.values.Each(func(name string)bool{
        h,known:=util.ScalaUTF16StringHash(name)
        if !known{return false}
        hashes=append(hashes,h)
        return true
    }){return 0,false}
    return util.ScalaSetValueHash(hashes),true
}
