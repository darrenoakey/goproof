// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Verifier.scala134 DefaultDependency primary fields.
package silver
type sourceDefaultDependencyOwner struct{self *DefaultDependency;name,version,location string}
func ScopedSourceNewDefaultDependency(name,version,location string)(*DefaultDependency,bool){
 for _,v:=range []string{name,version,location}{if _,k:=SourceCauseStringEqual(v,v);!k{return nil,false}}
 d:=&DefaultDependency{name:name,version:version,location:location};d.sourceDependency=&sourceDefaultDependencyOwner{d,name,version,location};return d,true
}
func ScopedSourceDefaultDependencyKnown(d *DefaultDependency)bool{return d!=nil&&d.sourceDependency!=nil&&d.sourceDependency.self==d&&d.sourceDependency.name==d.name&&d.sourceDependency.version==d.version&&d.sourceDependency.location==d.location}
func(d *DefaultDependency)requireSourceDependency(){if !ScopedSourceDefaultDependencyKnown(d){panic(SourceAnnotationInfoUnavailable{Stage:"source DefaultDependency owner unavailable"})}}
