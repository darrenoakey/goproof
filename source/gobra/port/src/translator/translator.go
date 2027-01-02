// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/translator/Translator.scala,
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 (blob 3dd55d9e21bdbd78918581825226c913f78b1bfc).
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Translation notes:
//   - `object Translator` becomes the package-level functions Translate and SortAst.
//   - The curried config parameter is an ordinary trailing parameter, as gobra.go passes it.
//   - Exceptions (Violation, a missing packageInfoInputMap key) are panics.
//   - Scala orders strings by UTF-16 code units. Go orders them by bytes, which differs for supplementary characters.
//
// Provisional dependencies (real, not yet ported; no fallback is substituted):
//   - translator/encodings/programs.NewProgramsImpl and its Translate(*in.Program, context.TranslatorConfig)
//     backend.BackendVerifierTask (ProgramsImpl.scala; programs_impl.go is only a source contract so far).
//   - translator/transformers: ViperTransformer, with Transform(backend.BackendVerifierTask)
//     util.Either[[]verifier.AbstractError, backend.BackendVerifierTask], NewAssumeTransformer and
//     NewTerminationDomainTransformer (ViperTransformer.scala, AssumeTransformer.scala,
//     TerminationDomainTransformer.scala). The package does not exist yet.
//   - frontend.GobraReporter.Report (Reporter.scala). The interface in config.go is only a marker.
//   - reporting.NewTransformerFailureMessage, reporting.NewGeneratedViperMessage (Message.scala) and
//     reporting.BackTrackInfo (BackTranslator.scala).
//   - viper/silver/verifier.AbstractError with Pos and ReadableMessage.
//   - viper/silver/ast: Program with Domains, Fields, Functions, Predicates, Methods, Extensions, Pos, Info, ErrT and
//     CheckTransitively; Domain with Name, Functions, Axioms, TypVars, Pos, Info and ErrT; Name on DomainFunc and on
//     every Member; NewProgram and NewDomain. NewDomain has the signature used by the encodings, which leaves
//     Silver's defaulted parameter `interpretations` at None.
//   - viper/silver/ast/pretty.FastPrettyPrinter.Pretty.
//     INTEGRATION: the separate Silver port has a single package gobra-direct/viper/silver, pointer nodes, a NewDomain
//     with an explicit interpretations parameter, and calls this method Pretty2.
//   - INTEGRATION: backend_verifier.go imports a package frontend/config that does not exist; it affects this file only
//     through backend.BackendVerifierTask.
package translator

import (
	"fmt"
	"slices"
	"strings"
	"unicode/utf16"
    "unicode/utf8"
    "gobra-direct/viper/deps/timsort"

	in "gobra-direct/ast/ast_internal"
	"gobra-direct/backend"
	"gobra-direct/frontend"
	"gobra-direct/reporting"
	"gobra-direct/translator/context"
	"gobra-direct/translator/dflt"
	"gobra-direct/translator/encodings/programs"
	"gobra-direct/translator/transformers"
	"gobra-direct/util"
	vpr "gobra-direct/viper/silver"
	"gobra-direct/viper/rt"
)

// createConsistencyErrors is generic because Scala's Seq is covariant: checkTransitively returns Silver's
// ConsistencyErrors, transformers return arbitrary AbstractErrors.
func createConsistencyErrors[E vpr.AbstractError](errs []E) []reporting.VerifierError {
	res := make([]reporting.VerifierError, len(errs))
	for i, err := range errs {
		var pos *vpr.SourcePosition
		if sp, ok := err.Pos().(vpr.AbstractSourcePosition); ok {
			// Translator.scala: Some(new SourcePosition(sp.file, sp.start, sp.end)); flat Silver returns the node pointer.
			pos = vpr.NewSourcePosition(sp.File(), sp.Start(), sp.End())
		}
		res[i] = reporting.NewConsistencyError(err.ReadableMessage(), pos)
	}
	return res
}

// Translate encodes program as a Viper program and applies the Viper-to-Viper transformations to it.
func Translate(program *in.Program, pkgInfo *frontend.PackageInfo, config frontend.Config) util.Either[[]reporting.VerifierError, backend.BackendVerifierTask] {
    return translateWithSourceMode(program,pkgInfo,config,false)
}

// Actual Translator.translate body selected only by the dormant named
// Gobra Encode continuation. Its retained table must be the actual scoped
// source table of the transformed Program; the surrounding request owns
// provenance and evidence. Not a new verifier or a legacy table fallback.
func ScopedSourceTranslate(program *in.Program,pkgInfo *frontend.PackageInfo,config frontend.Config) util.Either[[]reporting.VerifierError,backend.BackendVerifierTask]{
    if program==nil||program.Table==nil{panic(in.ScopedLookupTableUnavailable{Stage:"source encoding Program table"})}
    if _,selected:=program.Table.ScopedSourceFields();!selected{panic(in.ScopedLookupTableUnavailable{Stage:"source encoding table mode"})}
    return translateWithSourceMode(program,pkgInfo,config,true)
}

func translateWithSourceMode(program *in.Program,pkgInfo *frontend.PackageInfo,config frontend.Config,sourceMode bool) util.Either[[]reporting.VerifierError,backend.BackendVerifierTask]{
    var translationConfig *dflt.DfltTranslatorConfig
    if sourceMode{
        translationConfig=dflt.NewScopedSourceDfltTranslatorConfig(&config)
    }else{
        translationConfig=dflt.NewDfltTranslatorConfig(dflt.DfltTranslatorConfigComponents{},&config)
    }
	programTranslator := programs.NewProgramsImpl()
    var task backend.BackendVerifierTask
    if sourceMode{task=programTranslator.ScopedSourceTranslate(program,translationConfig)}else{
        task=programTranslator.Translate(program,translationConfig)
    }

    // Actual source transformer constructor order: Assume first,
    // then TerminationDomainTransformer. Only the dormant selected
    // source path supplies the exact source Type distinct law.
    assumeTransformer:=transformers.NewAssumeTransformer()
    var terminationTransformer transformers.ViperTransformer
    if sourceMode{terminationTransformer=transformers.NewScopedSourceTerminationDomainTransformer()}else{
        terminationTransformer=transformers.NewTerminationDomainTransformer()
    }
    viperTransformers:=[]transformers.ViperTransformer{assumeTransformer,terminationTransformer}

	transformedTask := util.Either[[]reporting.VerifierError, backend.BackendVerifierTask]{Right: task}
	for _, transformer := range viperTransformers {
		// the first failure is kept and skips all remaining transformers
		if transformedTask.IsLeft {
			break
		}
		res := transformer.Transform(transformedTask.Right)
		if res.IsLeft {
			transformedTask = util.Either[[]reporting.VerifierError, backend.BackendVerifierTask]{IsLeft: true, Left: createConsistencyErrors(res.Left)}
		} else {
			transformedTask = util.Either[[]reporting.VerifierError, backend.BackendVerifierTask]{Right: res.Right}
		}
	}

	if config.CheckConsistency {
		// As in Scala, a transformer failure is a violation here, too, and hence is not reported below.
		if transformedTask.IsLeft {
			util.Violation(verifierErrorsString(transformedTask.Left))
		}
		if consistencyErrs := transformedTask.Right.Program.CheckTransitively(); len(consistencyErrs) != 0 {
			util.Violation(verifierErrorsString(createConsistencyErrors(consistencyErrs)))
		}
	}

    var inputs []string
    if sourceMode{inputs=scopedSourcePackageInputNames(config,pkgInfo)}else{inputs=packageInputNames(config,pkgInfo)}
	if transformedTask.IsLeft {
		config.Reporter.Report(reporting.NewTransformerFailureMessage(inputs, transformedTask.Left))
	} else {
		transformed := transformedTask.Right
		config.Reporter.Report(reporting.NewGeneratedViperMessage(config.TaskName, inputs,
			func() *vpr.Program { return SortAst(transformed.Program) },
			func() reporting.BackTrackInfo { return transformed.Backtrack }).WithScopedStatsLifetime(config.ScopedStatsTaskLifetime()))
	}
	return transformedTask
}

// verifierErrorsString is Vector[VerifierError].toString.
func verifierErrorsString(errs []reporting.VerifierError) string {
	parts := make([]string, len(errs))
	for i, err := range errs {
		parts[i] = err.String()
	}
	return "Vector(" + strings.Join(parts, ", ") + ")"
}

// packageInputNames is config.packageInfoInputMap(pkgInfo).map(_.name). The Go map is keyed by pointer, while Scala's
// PackageInfo equality is by id.
func packageInputNames(config frontend.Config, pkgInfo *frontend.PackageInfo) []string {
	for info, inputs := range config.PackageInfoInputMap {
		if pkgInfo.Equals(info) {
			names := make([]string, len(inputs))
			for i, input := range inputs {
				names[i] = input.Name()
			}
			return names
		}
	}
	// Translator.scala: config.packageInfoInputMap(pkgInfo) throws NoSuchElementException. PackageInfo is not a case
	// class and overrides only hashCode (frontend/Source.scala), so the key prints as Object.toString.
	panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: viper.gobra.frontend.PackageInfo@%x", uint32(pkgInfo.HashCode()))))
}

// Actual retained source Map.apply(pkgInfo).map(_.name) after
// translation/transformers and consistency, in source Vector order.
func scopedSourcePackageInputNames(config frontend.Config,pkgInfo *frontend.PackageInfo)[]string{
    sources:=config.RequireScopedSourcePackageInputs(pkgInfo)
    names:=make([]string,len(sources))
    for i,source:=range sources{names[i]=source.Name()}
    return names
}

// SortAst sorts AST members alphabetically to ease the comparison of (similar) Viper ASTs
func SortAst(program *vpr.Program) *vpr.Program {
    if vpr.ScopedSourceProgramMarked(program){
        return vpr.ScopedSourceSortProgram(program,compareStrings,func(a,b vpr.DomainAxiom)int{
            return compareStrings(vpr.FastPrettyPrinter.Pretty2(a),vpr.FastPrettyPrinter.Pretty2(b))
        })
    }
	sortDomain := func(domain *vpr.Domain) *vpr.Domain {
		return vpr.NewDomain(
			domain.Name(),
			sortedByName(domain.Functions()),
			sortedBy(domain.Axioms(), func(axiom vpr.DomainAxiom) string { return vpr.FastPrettyPrinter.Pretty2(axiom) }),
			domain.TypVars(),
			rt.None[rt.Map[string, string]](),
			domain.Pos(), domain.Info(), domain.ErrT(),
		)
	}

	domains := make([]*vpr.Domain, len(program.Domains()))
	for i, domain := range program.Domains() {
		domains[i] = sortDomain(domain)
	}

	return vpr.NewProgram(
		sortedByName(domains),
		sortedByName(program.Fields()),
		sortedByName(program.Functions()),
		sortedByName(program.Predicates()),
		sortedByName(program.Methods()),
		sortedByName(program.Extensions()),
		program.Pos(), program.Info(), program.ErrT(),
	)
}

// sortedByName is xs.sorted(Ordering.by(_.name)), i.e. memberOrdering and domainFnOrdering.
func sortedByName[T interface{ Name() string }](xs []T) []T {
	return sortedBy(xs, func(x T) string { return x.Name() })
}

// Actual source Seq.sorted(Ordering.by(key)) path: on length 0/1 no
// comparator call; otherwise Scala SeqOps uses java.util.Arrays.sort
// with the supplied comparator. ArraySeq.ofRef has the same comparator
// path. Preserve actual JDK21 comparison demand order, including lazy
// domain-axiom pretty printing. The native slice is a value projection,
// not a claim of retained Scala Seq builder/reference identity.
func sortedBy[T any](xs []T, key func(T) string) []T {
    if !timsort.SourceLength(len(xs)){panic(in.ScopedLookupTableUnavailable{Stage:"source Translator.sortAst sequence length"})}
    sorted:=slices.Clone(xs)
    // Ordering.by.compare evaluates f(x) then f(y) each time, no
    // pre-rendered key cache or native stable sort.
    timsort.Sort(sorted,func(a,b T)int{return compareStrings(key(a),key(b))})
    return sorted
}

// java.lang.String.compareTo: first differing UTF-16 code unit's
// difference, else the UTF-16 length difference. Reject malformed
// native strings rather than invent Java replacement characters.
func compareStrings(a,b string)int{
    if !utf8.ValidString(a)||!utf8.ValidString(b){panic(in.ScopedLookupTableUnavailable{Stage:"source Translator.sortAst String key"})}
    x,y:=utf16.Encode([]rune(a)),utf16.Encode([]rune(b))
    if !timsort.SourceLength(len(x))||!timsort.SourceLength(len(y)){panic(in.ScopedLookupTableUnavailable{Stage:"source Translator.sortAst String length"})}
    n:=len(x)
    if len(y)<n{n=len(y)}
    for i:=0;i<n;i++{
        if x[i]!=y[i]{return int(x[i])-int(y[i])}
    }
    return len(x)-len(y)
}
