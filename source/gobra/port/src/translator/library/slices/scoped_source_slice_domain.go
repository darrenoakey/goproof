// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual SlicesImpl.scala189–244,347–354 source lazy deconstructor Vector
// result, original five forced axioms before right-associative prepends,
// mixed Domain List/Vec/List. Inner app/axiom and metadata held.
package slices
import(
    in "gobra-direct/ast/ast_internal"
    "gobra-direct/viper/deps/sourcewriterlist"
    vpr "gobra-direct/viper/silver"
)
func sourceSliceDomainFunc(name string,args sourcewriterlist.List[*vpr.LocalVarDecl],typ vpr.Type)*vpr.DomainFunc{
    f,known:=vpr.NewScopedSourceDomainFuncList(name,args,typ,false,np,ni,domainName,nt)
    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice DomainFunc"})};return f
}
func sourceSlicePrepend(a vpr.DomainAxiom,v in.SourceDesugarResultVector[vpr.DomainAxiom])in.SourceDesugarResultVector[vpr.DomainAxiom]{
    return in.NewSourceDesugarResultVectorFromMappedResult(append([]vpr.DomainAxiom{a},v.Values()...))
}
func(s *SlicesImpl)sourceSliceDomain()*vpr.Domain{
    // Actual functions Seq literal before first axiom demand.
    funcs:=sourcewriterlist.Literal[*vpr.DomainFunc](s.sarrayFunc.get(),s.soffsetFunc.get(),s.slenFunc.get(),s.scapFunc.get(),s.smakeFunc.get())
    // Right-assoc Scala evaluation captures left operands in this
    // original order, then actual Vec prepends right-to-left.
    off:=s.sliceOffsetNonnegAxiom.get()
    length:=s.sliceLenNonnegAxiom.get()
    cap:=s.sliceLenLeqCapAxiom.get()
    arr:=s.sliceCapLeqAlenAxiom.get()
    cons:=s.sliceConstructorOverDecons.get()
    ax:=s.deconstructorsOverConstr.get().source
    ax=sourceSlicePrepend(cons,ax)
    ax=sourceSlicePrepend(arr,ax)
    ax=sourceSlicePrepend(cap,ax)
    ax=sourceSlicePrepend(length,ax)
    ax=sourceSlicePrepend(off,ax)
    tv:=sourcewriterlist.Literal(s.typeVar)
    d,known:=vpr.NewScopedSourceMixedDomain(domainName,vpr.ScopedSourceMixedDomainFields{
        Functions:vpr.SourceDomainSeqList(funcs),Axioms:vpr.SourceDomainSeqVector(ax.SourceEffects()),TypVars:vpr.SourceDomainSeqList(tv),
    },np,ni,nt)
    if !known{panic(vpr.SourceAnnotationInfoUnavailable{Stage:"actual source Slice mixed Domain"})}
    return d
}
