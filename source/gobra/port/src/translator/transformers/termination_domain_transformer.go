// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/transformers/TerminationDomainTransformer.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built or tested.
//
// StringViperAstProvider re-binds Silver's Self() to itself, so Silver's Execute calls the Reset3 override below.
package transformers

import (
	"fmt"
	"slices"
	"strings"

	"gobra-direct/backend"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/deps/sourceoption"
	"gobra-direct/viper/deps/sourcewriterlist"
	"gobra-direct/viper/silicon"
	"gobra-direct/viper/silver"
)

// TerminationDomainTransformer imports the termination domains that the decreases measures of the program need.
//
// This class should be removed in the future because Viper already implements inference of
// imports for termination domains. However, at the moment, Viper performs the inference in
// `beforeVerify`, which is already too late.
type TerminationDomainTransformer struct{
    sourceMeasureDistinct bool // actual selected source translation only
}

var _ ViperTransformer = (*TerminationDomainTransformer)(nil)

func NewTerminationDomainTransformer() *TerminationDomainTransformer {
	return &TerminationDomainTransformer{}
}

// Actual source transformer instance selected by the dormant named
// Encode body. Unknown source Type law is technical, not an import
// fallback or verifier error. Ordinary constructor remains unchanged.
func NewScopedSourceTerminationDomainTransformer()*TerminationDomainTransformer{
    return &TerminationDomainTransformer{sourceMeasureDistinct:true}
}
type scopedSourceMeasureDistinctUnavailable struct{}
func (scopedSourceMeasureDistinctUnavailable) Error()string{return "source termination measure Type distinct unavailable"}

const (
	declarationImport = "decreases/declaration.vpr"
	allImport         = "decreases/all.vpr"
)

// type2Import returns the file with the termination domain for typ.
func type2Import(typ silver.Type) string {
	switch typ {
	case silver.Bool:
		return "decreases/bool.vpr"
	case silver.Int:
		return "decreases/int.vpr"
	case silver.Perm:
		return "decreases/rational.vpr"
	case silver.Ref:
		return "decreases/ref.vpr"
	}
	switch t := typ.(type) {
	case *silver.MultisetType:
		return "decreases/multiset.vpr"
	case *silver.SeqType:
		return "decreases/seq.vpr"
	case *silver.SetType:
		return "decreases/set.vpr"
	case *silver.DomainType:
		if t.DomainName() == silver.PredicateInstanceObj.PredicateInstanceDomainName() {
			return "decreases/predicate_instance.vpr"
		}
	}
	return allImport // fallback
}

func (x *TerminationDomainTransformer) Transform(task backend.BackendVerifierTask) util.Either[[]silver.AbstractError, backend.BackendVerifierTask] {
	// constructs a separate Viper program (as a string) that should be parsed
	// after parsing this separate Viper program, the resulting AST is combined with `task`

    if x.sourceMeasureDistinct{
        progWithImports,known:=sourceTerminationImports(task.Program)
        if !known{panic(scopedSourceMeasureDistinctUnavailable{})}
        return x.sourceTerminationParseCombine(task,progWithImports)
    }
	// find the types of all expressions used as decreases measures
	measureTypes := silver.Node_DeepCollect(task.Program, func(n silver.Node) ([]silver.Type, bool) {
		t, ok := n.(*silver.DecreasesTuple)
		if !ok {
			return nil, false
		}
		types := make([]silver.Type, len(t.TupleExpressions()))
		for i, e := range t.TupleExpressions() {
			types[i] = e.Typ()
		}
		return types, true
	})
	// does program contain any (possibly empty) decreases tuples?
	containsTerminationChecks := len(measureTypes) != 0
    var imports []string
    if x.sourceMeasureDistinct{
        // Original source flatten.distinct.map(type2Import).distinct.
        // Reuse the actual already-collected measureTypes; do not
        // traverse program again or turn unknown equality into allImport.
        var known bool
        imports,known=sourceDistinctMeasureImports(measureTypes)
        if !known{panic(scopedSourceMeasureDistinctUnavailable{})}
    }else{
	// map these types to the respective files that should be imported
	// (Scala also removes duplicate types first, which does not change the distinct imports or their order)
	for _, types := range measureTypes {
		for _, typ := range types {
			if imp := type2Import(typ); !slices.Contains(imports, imp) {
				imports = append(imports, imp)
			}
		}
	}
    }
	// we need at least `declarationImport` if there is any tuple decreases measure. However, we do not need to import
	// this file if we already import any other file with the domain for a particular type
	if len(imports) == 0 && containsTerminationChecks {
		imports = []string{declarationImport}
	}
	// if `allImport` is in the list of files that should be imported, we can ignore all others and instead only import
	// `allImport`
	filteredImports := imports
	if slices.Contains(imports, allImport) {
		filteredImports = []string{allImport}
	}
	lines := make([]string, len(filteredImports))
	for i, p := range filteredImports {
		lines[i] = fmt.Sprintf("import <%s>", p)
	}

	vprProgram := x.parseVpr(strings.Join(lines, "\n"))
	if vprProgram.IsLeft {
		return util.Either[[]silver.AbstractError, backend.BackendVerifierTask]{IsLeft: true, Left: vprProgram.Left}
	}
	return util.Either[[]silver.AbstractError, backend.BackendVerifierTask]{Right: x.combine(task, vprProgram.Right)}
}

func (*TerminationDomainTransformer) parseVpr(program string) util.Either[[]silver.AbstractError, *silver.Program] {
	frontend := NewStringViperAstProvider(program, silver.NoopReporter)
	frontend.Execute(nil, rt.None[silver.FileLoader]())
	if errs := frontend.Errors(); len(errs) != 0 {
		return util.Either[[]silver.AbstractError, *silver.Program]{IsLeft: true, Left: errs}
	}
	return util.Either[[]silver.AbstractError, *silver.Program]{Right: frontend.TranslationResult()}
}

func (*TerminationDomainTransformer) combine(task backend.BackendVerifierTask, other *silver.Program) backend.BackendVerifierTask {
	prog := task.Program
	// task is a copy, i.e. the task of the caller is unchanged
	task.Program = silver.NewProgram(
		slices.Concat(prog.Domains(), other.Domains()),
		slices.Concat(prog.Fields(), other.Fields()),
		slices.Concat(prog.Functions(), other.Functions()),
		slices.Concat(prog.Predicates(), other.Predicates()),
		slices.Concat(prog.Methods(), other.Methods()),
		slices.Concat(prog.Extensions(), other.Extensions()),
		prog.Pos(), prog.Info(), prog.ErrT(),
	)
	return task
}

// StringViperAstProvider is a Viper AST provider taking an in-memory Viper program (as a string) as input instead of
// reading it from a file.
type StringViperAstProvider struct {
    *silver.ViperAstProvider
    program string // actual retained constructor argument
    sourceDefaultBackendFormat bool
}

var _ silver.SilFrontend = (*StringViperAstProvider)(nil)

// NewStringViperAstProvider creates the provider. Scala's default reporter is NoopReporter.
// Actual selected source-only constructor, retained program argument
// and most-derived Self before inherited frontend/parser/plugin fields.
// Not yet selected by parseVpr until the parser translation boundary.
func NewScopedSourceStringViperAstProvider(program string,reporter silver.Reporter,reflection ...*silver.ScopedSourcePluginReflection)*StringViperAstProvider{
    p:=&StringViperAstProvider{ViperAstProvider:&silver.ViperAstProvider{},program:program,sourceDefaultBackendFormat:true}
    p.ViperAstProvider.InitScopedSourceViperAstProvider(p,reporter,nil,false,reflection...)
    return p
}
// Selected actual inherited SilFrontend.backendTypeFormat = None.
// This witness belongs to the concrete source constructor, not an
// arbitrary native Option projection or a backend override.
func(p *StringViperAstProvider)ScopedSourceBackendTypeFormat(base *silver.SilFrontendBase)(sourceoption.Option[string],bool){
 if p==nil||p.ViperAstProvider==nil||!p.sourceDefaultBackendFormat||p.Self()!=p||base!=&p.ViperAstProvider.SilFrontendBase{return sourceoption.Option[string]{},false}
 return sourceoption.None[string](),true
}
func NewStringViperAstProvider(program string, reporter silver.Reporter) *StringViperAstProvider {
    p:=&StringViperAstProvider{
        ViperAstProvider:silver.NewViperAstProvider(reporter,nil,false),
        program:program,
    }
    p.InitSelf(p)
    return p
}

// Pinned original override directly reinitializes the inherited
// DefaultFrontend state/fields with the actual retained program text.
// Do not call the ordinary reset's FileLoader or rebuild plugin managers.
func (p *StringViperAstProvider) Reset3(input *rt.Path){
    p.ViperAstProvider.SilFrontendBase.DefaultFrontendBase.Reset3FromSourceText(input,p.program)
}

// Original super.execute forwards the supplied optional loader as-is,
// allowing SilFrontend.execute to replace its loader only on Some.
// The original dummy file path remains inputFile; no inputLoader shim.
func(p *StringViperAstProvider)executeScopedSource(args sourcewriterlist.List[string],loader sourceoption.Option[silver.FileLoader],bindings ...*silver.ScopedSourceFrontendExecution){
 if p==nil||p.ViperAstProvider==nil||!p.sourceDefaultBackendFormat||p.Self()!=p||!args.Known()||!loader.Known(){panic(silver.SourceAnnotationInfoUnavailable{Stage:"actual source StringViperAstProvider.execute"})}
 // Original List ++ Seq literal after independent dummy filename.
 suffix:=sourcewriterlist.Literal("--ignoreFile",silicon.SiliconObj.DummyInputFilename())
 p.ViperAstProvider.SilFrontendBase.ExecuteScopedSource(sourcewriterlist.Concat(args,suffix),loader,bindings...)
}
func (p *StringViperAstProvider) Execute(args []string,loader rt.Option[silver.FileLoader]){
    p.ViperAstProvider.Execute(
        append(slices.Clone(args),"--ignoreFile",silicon.SiliconObj.DummyInputFilename()),
        loader,
    )
}
