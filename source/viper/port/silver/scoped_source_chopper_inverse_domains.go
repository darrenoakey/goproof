// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala819–833 inverse domain regions and groups.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/deps/sourcewriterlist")
type sourceChopperInverseDomainAxiom struct{axiom DomainAxiom;domain *Domain}
func sourceChopperDomainKnown(d *Domain)bool{_,_,k:=scopedSourceDomainFields(d);return k}
func sourceChopperDomainEqual(a,b *Domain)(bool,bool){if !sourceChopperDomainKnown(a)||!sourceChopperDomainKnown(b){return false,false};return sourceProgramScopeNodeEqual(a,b,make(map[sourceParsedNodePair]bool))}
func sourceChopperDomainSame(a,b *Domain)(bool,bool){return a==b,sourceChopperDomainKnown(a)&&sourceChopperDomainKnown(b)}
func sourceChopperInverseDomainFunctionKnown(p *sourceChopperInverseDomainFunction)bool{return p!=nil&&scopedSourceDomainFuncKnown(p.function)&&sourceChopperDomainKnown(p.domain)}
func sourceChopperInverseDomainFunctionHash(p *sourceChopperInverseDomainFunction)(uint32,bool){
 if !sourceChopperInverseDomainFunctionKnown(p){return 0,false};a,k:=sourceChopperDomainFuncHash(p.function);if !k{return 0,false};b,k:=sourceChopperDomainHash(p.domain);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("Tuple2",a,b)
}
func sourceChopperInverseDomainFunctionEqual(a,b *sourceChopperInverseDomainFunction)(bool,bool){
 if !sourceChopperInverseDomainFunctionKnown(a)||!sourceChopperInverseDomainFunctionKnown(b){return false,false};if a==b{return true,true}
 same,k:=sourceProgramScopeNodeEqual(a.function,b.function,make(map[sourceParsedNodePair]bool));if !k||!same{return same,k};return sourceChopperDomainEqual(a.domain,b.domain)
}
func sourceChopperInverseDomainAxiomKnown(p *sourceChopperInverseDomainAxiom)bool{return p!=nil&&sourceProgramScopeProductAdmitted(p.axiom)&&sourceChopperDomainKnown(p.domain)}
func sourceChopperInverseDomainAxiomHash(p *sourceChopperInverseDomainAxiom)(uint32,bool){
 if !sourceChopperInverseDomainAxiomKnown(p){return 0,false};a,k:=sourceChopperAxiomHash(p.axiom);if !k{return 0,false};b,k:=sourceChopperDomainHash(p.domain);if !k{return 0,false};return scalavalue.ScalaCaseClassValueHash("Tuple2",a,b)
}
func sourceChopperInverseDomainAxiomEqual(a,b *sourceChopperInverseDomainAxiom)(bool,bool){
 if !sourceChopperInverseDomainAxiomKnown(a)||!sourceChopperInverseDomainAxiomKnown(b){return false,false};if a==b{return true,true}
 same,k:=sourceProgramScopeNodeEqual(a.axiom,b.axiom,make(map[sourceParsedNodePair]bool));if !k||!same{return same,k};return sourceChopperDomainEqual(a.domain,b.domain)
}
func sourceChopperInverseDomains(t *sourceChopperInverseTables,vertices scalachamp.Set[Vertex])(sourcewriterlist.List[*Domain],bool){
 var no sourcewriterlist.List[*Domain]
 domains,k:=scalachamp.NewOps(sourceChopperDomainHash,sourceChopperDomainEqual,sourceChopperDomainSame);if !k{return no,false}
 fops,k:=scalachamp.NewOps(sourceChopperInverseDomainFunctionHash,sourceChopperInverseDomainFunctionEqual,func(a,b *sourceChopperInverseDomainFunction)(bool,bool){return a==b,sourceChopperInverseDomainFunctionKnown(a)&&sourceChopperInverseDomainFunctionKnown(b)});if !k{return no,false}
 fs,k:=sourceChopperSetCollect(vertices,fops,func(v Vertex)(*sourceChopperInverseDomainFunction,bool,bool){x,k:=v.(*DomainFunction);if !k{return nil,false,true};p,k:=t.domainFunctions.ApplyQualified(x.FuncName());return p,true,k&&sourceChopperInverseDomainFunctionKnown(p)});if !k{return no,false}
 fl,k:=sourceChopperSetToList(fs);if !k{return no,false}
 fg,k:=sourcewriterlist.GroupMap(fl,domains,func(p *sourceChopperInverseDomainFunction)(*Domain,bool){return p.domain,true},func(p *sourceChopperInverseDomainFunction)(*DomainFunc,bool){return p.function,true});if !k{return no,false}
 aops,k:=scalachamp.NewOps(sourceChopperInverseDomainAxiomHash,sourceChopperInverseDomainAxiomEqual,func(a,b *sourceChopperInverseDomainAxiom)(bool,bool){return a==b,sourceChopperInverseDomainAxiomKnown(a)&&sourceChopperInverseDomainAxiomKnown(b)});if !k{return no,false}
 as,k:=sourceChopperSetCollect(vertices,aops,func(v Vertex)(*sourceChopperInverseDomainAxiom,bool,bool){x,k:=v.(*Vertices_DomainAxiom);if !k{return nil,false,true};a,d:=x.V(),x.D();return &sourceChopperInverseDomainAxiom{a,d},true,true});if !k{return no,false}
 al,k:=sourceChopperSetToList(as);if !k{return no,false}
 ag,k:=sourcewriterlist.GroupMap(al,domains,func(p *sourceChopperInverseDomainAxiom)(*Domain,bool){return p.domain,true},func(p *sourceChopperInverseDomainAxiom)(DomainAxiom,bool){return p.axiom,true});if !k{return no,false}
 ds,k:=sourceChopperSetCollect(vertices,domains,func(v Vertex)(*Domain,bool,bool){x,k:=v.(*Vertices_DomainType);if !k{return nil,false,true};typ,k:=sourceChopperDomainVertexFields(x);if !k{return nil,true,false};d,k:=t.domains.ApplyQualified(typ.DomainName());return d,true,k&&sourceChopperDomainKnown(d)});if !k{return no,false}
 dl,k:=sourceChopperSetToList(ds);if !k{return no,false}
 fk,k:=scalachamp.NewSourceMapKeySet(fg);if !k{return no,false};combined,k:=sourcewriterlist.AppendMapKeys(dl,fk);if !k{return no,false}
 ak,k:=scalachamp.NewSourceMapKeySet(ag);if !k{return no,false};combined,k=sourcewriterlist.AppendMapKeys(combined,ak);if !k{return no,false}
 seen,k:=scalachamp.NewSourceDistinctSet(domains);if !k{return no,false};total,k:=sourcewriterlist.DistinctQualified(combined,seen.Add);if !k{return no,false}
 return sourcewriterlist.MapQualified(total,func(d *Domain)(*Domain,bool){
    funcs,k:=fg.GetOrElse(d,func()(sourcewriterlist.List[*DomainFunc],bool){return sourcewriterlist.Nil[*DomainFunc](),true});if !k{return nil,false}
    axioms,k:=ag.GetOrElse(d,func()(sourcewriterlist.List[DomainAxiom],bool){return sourcewriterlist.Nil[DomainAxiom](),true});if !k{return nil,false}
    return sourceChopperInverseDomainCopy(d,funcs,axioms)
 })
}
