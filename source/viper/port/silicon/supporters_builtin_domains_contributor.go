// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/supporters/BuiltinDomainsContributor.scala

package silicon

import (
	"errors"
	"fmt"
	"io"
	"net/url"
	"os"
	"sync"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// BuiltinDomainsContributor is the abstract class contributing the axiomatisation of
// builtin domains (sets, maps, multisets, sequences) that are instantiated by the program.
type BuiltinDomainsContributor interface {
	PreambleContributor[Sort, *DomainFun, Term]
	Is_BuiltinDomainsContributor()

	// BuiltinDomainTypeTag is the type test of the builtin domain type (ClassTag in Scala).
	BuiltinDomainTypeTag() func(any) (silver.GenericType, bool)
	DefaultSourceResource() string
	UserProvidedSourceFilepath() rt.Option[string]
	SourceUrl() *url.URL
	SourceDomainName() string
	DomainTranslator() DomainsTranslator[Term]
	TargetSortFactory(argumentSorts []Sort) Sort
	SymbolConverter() *BuiltinDomainAwareSymbolConverter

	Reset()
	Start()
	Stop()
	Analyze(program *silver.Program)
	ComputeGroundTypeInstances(program *silver.Program) *InsertionOrderedSet[silver.GenericType]
	TransformSourceDomain(sourceDomain *silver.Domain) *silver.Domain
	TransformSourceDomainInstance(sourceDomain *silver.Domain, typ *silver.DomainType) *silver.Domain
	CollectSorts(domainTypes []*silver.DomainType)
	CollectFunctions(domains rt.Set[rt.Tuple2[*silver.DomainType, *silver.Domain]], program *silver.Program)
	CollectAxioms(domains rt.Set[rt.Tuple2[*silver.DomainType, *silver.Domain]])
	TranslateAxiom(ax silver.DomainAxiom, d *silver.DomainType) Term
	SortsAfterAnalysis() []Sort
	DeclareSortsAfterAnalysis(sink ProverLike)
	SymbolsAfterAnalysis() []*DomainFun
	DeclareSymbolsAfterAnalysis(sink ProverLike)
	AxiomsAfterAnalysis() []Term
	EmitAxiomsAfterAnalysis(sink ProverLike)
}

// BuiltinDomainsContributorBase holds the state and the concrete behaviour of BuiltinDomainsContributor.
// Overridable members are called through Self().
type BuiltinDomainsContributorBase struct {
	rt.SelfHolder
    sourceBuiltin *sourceBuiltinDomainOwner
	sourceUrl          rt.Lazy[any]
	symbolConverter    rt.Lazy[*BuiltinDomainAwareSymbolConverter]
	collectedSorts     *InsertionOrderedSet[Sort]
	collectedFunctions *InsertionOrderedSet[*DomainFun]
	collectedAxioms    *InsertionOrderedSet[Term]
}

// InitBuiltinDomainsContributor initialises the state of the base class (constructor body).
func (b *BuiltinDomainsContributorBase) InitBuiltinDomainsContributor(self any) {
    b.requireOrdinaryBuiltinDomains()
	b.InitSelf(self)
	b.collectedSorts = InsertionOrderedSetObj_Empty[Sort]()
	b.collectedFunctions = InsertionOrderedSetObj_Empty[*DomainFun]()
	b.collectedAxioms = InsertionOrderedSetObj_Empty[Term]()
}

func (b *BuiltinDomainsContributorBase) self() BuiltinDomainsContributor {
	return b.Self().(BuiltinDomainsContributor)
}

func (b *BuiltinDomainsContributorBase) Is_PreambleContributor()        {}
func (b *BuiltinDomainsContributorBase) Is_BuiltinDomainsContributor() {}

// SourceUrl is the lazy val sourceUrl: URL.
func (b *BuiltinDomainsContributorBase) SourceUrl() *url.URL {
    b.requireOrdinaryBuiltinDomains()
	return b.sourceUrl.Get(func() any {
		s := b.self()
		if fp, ok := s.UserProvidedSourceFilepath().Unpack(); ok {
			return &url.URL{Scheme: "file", Path: builtinDomainsContributorAbsolutePath(fp)}
		}
		return builtinDomainsContributorResource(s.DefaultSourceResource())
	}).(*url.URL)
}

// SymbolConverter is a protected lazy val.
func (b *BuiltinDomainsContributorBase) SymbolConverter() *BuiltinDomainAwareSymbolConverter {
    b.requireOrdinaryBuiltinDomains()
	return b.symbolConverter.Get(func() *BuiltinDomainAwareSymbolConverter {
		s := b.self()
		return NewBuiltinDomainAwareSymbolConverter(s.SourceDomainName(), s.TargetSortFactory)
	})
}

/* Lifetime */

func (b *BuiltinDomainsContributorBase) Reset() {
    b.requireOrdinaryBuiltinDomains()
	b.collectedSorts = InsertionOrderedSetObj_Empty[Sort]()
	b.collectedFunctions = InsertionOrderedSetObj_Empty[*DomainFun]()
	b.collectedAxioms = InsertionOrderedSetObj_Empty[Term]()
}

func (b *BuiltinDomainsContributorBase) Start() {}
func (b *BuiltinDomainsContributorBase) Stop()  {}

/* Functionality */

func (b *BuiltinDomainsContributorBase) Analyze(program *silver.Program) {
    b.requireOrdinaryBuiltinDomains()
	s := b.self()
	builtinDomainTypeInstances := s.ComputeGroundTypeInstances(program)

	/* Nothing to collect if the program doesn't use the builtin domain; avoids loading its source program */
	if builtinDomainTypeInstances.IsEmpty() {
		return
	}

	sourceProgram := b.loadProgramFromUrl(s.SourceUrl())
	sourceDomain := s.TransformSourceDomain(sourceProgram.FindDomain(s.SourceDomainName()))

	// List of all domains found in the program with their instantiations, i.e. the types they are used with
	sourceDomainTypeInstances := InsertionOrderedSetObj_Empty[*silver.DomainType]()
	for _, builtinTypeInstance := range builtinDomainTypeInstances.Iterator() {
		instantiation := rt.MapOf(rt.Zip(sourceDomain.TypVars(), builtinTypeInstance.TypeArguments())...)
		sourceDomainTypeInstances = sourceDomainTypeInstances.Incl(silver.DomainTypeObj.Apply(sourceDomain, instantiation))
	}

	sourceDomainInstantiationsWithType := b.instantiateWithDomain(sourceProgram, sourceDomain, sourceDomainTypeInstances)

	s.CollectSorts(sourceDomainTypeInstances.Iterator())
	s.CollectFunctions(sourceDomainInstantiationsWithType, program)
	s.CollectAxioms(sourceDomainInstantiationsWithType)
}

func (b *BuiltinDomainsContributorBase) ComputeGroundTypeInstances(program *silver.Program) *InsertionOrderedSet[silver.GenericType] {
    b.requireOrdinaryBuiltinDomains()
	s := b.self()
	out := InsertionOrderedSetObj_Empty[silver.GenericType]()
	for _, t := range program.GroundTypeInstances().ToSeq() {
		if g, ok := s.BuiltinDomainTypeTag()(t); ok {
			out = out.Incl(g)
		}
	}
	return out
}

/**
 * For each necessary domain type, instantiate the corresponding domain
 */
func (b *BuiltinDomainsContributorBase) instantiateWithDomain(sourceProgram *silver.Program,
	sourceDomain *silver.Domain,
	sourceDomainTypeInstances *InsertionOrderedSet[*silver.DomainType]) rt.Set[rt.Tuple2[*silver.DomainType, *silver.Domain]] {
    b.requireOrdinaryBuiltinDomains()
	s := b.self()
	out := rt.EmptySet[rt.Tuple2[*silver.DomainType, *silver.Domain]]()
	for _, domainType := range sourceDomainTypeInstances.Iterator() {
		/* TODO: Copied from DomainInstances.getInstanceMembers.
		 *       Cannot directly use that because it filters according to which domain instances
		 *       are used in the program from which the source domain was loaded, whereas the
		 *       instances should be filtered according to which are used in the program under
		 *       verification.
		 */
		functions := rt.Distinct(rt.Map1(sourceDomain.Functions(), func(f *silver.DomainFunc) *silver.DomainFunc {
			return silver.DomainInstances.Substitute(f, domainType.TypVarsMap(), sourceProgram)
		}))
		axioms := rt.Distinct(rt.Map1(sourceDomain.Axioms(), func(a silver.DomainAxiom) silver.DomainAxiom {
			return silver.DomainInstances.Substitute(a, domainType.TypVarsMap(), sourceProgram)
		}))

		instance := silver.NewDomain(sourceDomain.Name(), functions, axioms, sourceDomain.TypVars(), sourceDomain.Interpretations(), sourceDomain.Pos(), sourceDomain.Info(), sourceDomain.ErrT())

		out = out.Plus(rt.T2(domainType, s.TransformSourceDomainInstance(instance, domainType)))
	}
	return out
}

func (b *BuiltinDomainsContributorBase) TransformSourceDomain(sourceDomain *silver.Domain) *silver.Domain {
	return sourceDomain
}

func (b *BuiltinDomainsContributorBase) TransformSourceDomainInstance(sourceDomain *silver.Domain, typ *silver.DomainType) *silver.Domain {
	return sourceDomain
}

func (b *BuiltinDomainsContributorBase) CollectSorts(domainTypes []*silver.DomainType) {
    b.requireOrdinaryBuiltinDomains()
	s := b.self()
	rt.Assert(rt.Forall(domainTypes, func(d *silver.DomainType) bool { return d.IsConcrete() }), func() string {
		return "Expected only concrete domain types"
	})

	for _, domainType := range domainTypes {
		domainSort := s.SymbolConverter().ToSort(domainType)
		b.collectedSorts = b.collectedSorts.Incl(domainSort)
	}
}

func (b *BuiltinDomainsContributorBase) CollectFunctions(domains rt.Set[rt.Tuple2[*silver.DomainType, *silver.Domain]], program *silver.Program) {
    b.requireOrdinaryBuiltinDomains()
	domains.Foreach(func(d rt.Tuple2[*silver.DomainType, *silver.Domain]) {
		for _, df := range d.F2.Functions() {
			if df.Interpretation().IsEmpty() {
				b.collectedFunctions = b.collectedFunctions.Incl(rt.As[*DomainFun](b.self().SymbolConverter().ToFunction(df, program)))
			}
		}
	})
}

func (b *BuiltinDomainsContributorBase) CollectAxioms(domains rt.Set[rt.Tuple2[*silver.DomainType, *silver.Domain]]) {
    b.requireOrdinaryBuiltinDomains()
	domains.Foreach(func(d rt.Tuple2[*silver.DomainType, *silver.Domain]) {
		for _, ax := range d.F2.Axioms() {
			b.collectedAxioms = b.collectedAxioms.Incl(b.self().TranslateAxiom(ax, d.F1))
		}
	})
}

func (b *BuiltinDomainsContributorBase) TranslateAxiom(ax silver.DomainAxiom, d *silver.DomainType) Term {
    b.requireOrdinaryBuiltinDomains()
	s := b.self()
	/* Use builtin equality instead of the type-specific one.
	 * Uses of custom equality functions, i.e. applications of the uninterpreted equality function,
	 * are preserved.
	 */
	sortStrs := rt.Map1(d.TypVarsMap().Values(), func(t silver.Type) string {
		return rt.Str(s.SymbolConverter().ToSort(t))
	})
	domainName := fmt.Sprintf("%s[%s]", d.DomainName(), rt.MkString(sortStrs, "", ",", ""))
	return s.DomainTranslator().TranslateAxiom(ax, s.SymbolConverter().ToSort, true).Transform(
		rt.PF[Term, Term](func(t Term) (Term, bool) {
			if q, ok := t.(*Quantification); ok && q.Name() != "" {
				return q.Copy(func(c *QuantificationFields) {
					c.name = fmt.Sprintf("%s_%s", domainName, q.Name())
				}), true
			}
			if eq, ok := t.(Equals); ok {
				return BuiltinEqualsObj.Apply(rt.Tuple2[Term, Term]{F1: eq.P0(), F2: eq.P1()}), true
			}
			return nil, false
		}),
		func(Term) bool { return true },
		rt.EmptyPF[Term, Term](),
	)
}

func (b *BuiltinDomainsContributorBase) SortsAfterAnalysis() []Sort {
    b.requireOrdinaryBuiltinDomains()
	return b.collectedSorts.Iterator()
}

func (b *BuiltinDomainsContributorBase) DeclareSortsAfterAnalysis(sink ProverLike) {
    b.requireOrdinaryBuiltinDomains()
	for _, s := range b.self().SortsAfterAnalysis() {
		sink.Declare(SortDeclObj.Apply(s))
	}
}

func (b *BuiltinDomainsContributorBase) SymbolsAfterAnalysis() []*DomainFun {
    b.requireOrdinaryBuiltinDomains()
	return b.collectedFunctions.Iterator()
}

func (b *BuiltinDomainsContributorBase) DeclareSymbolsAfterAnalysis(sink ProverLike) {
    b.requireOrdinaryBuiltinDomains()
	for _, f := range b.self().SymbolsAfterAnalysis() {
		sink.Declare(FunctionDeclObj.Apply(f))
	}
}

func (b *BuiltinDomainsContributorBase) AxiomsAfterAnalysis() []Term {
    b.requireOrdinaryBuiltinDomains()
	return b.collectedAxioms.Iterator()
}

func (b *BuiltinDomainsContributorBase) EmitAxiomsAfterAnalysis(sink ProverLike) {
    b.requireOrdinaryBuiltinDomains()
	sink.AssumeAxioms(b.collectedAxioms, "Axioms from builtin domains contributor")
}

/* Utility */

func (b *BuiltinDomainsContributorBase) loadProgramFromUrl(u *url.URL) *silver.Program {
    b.requireOrdinaryBuiltinDomains()
	return BuiltinDomainsContributorObj.LoadProgramFromUrl(u, VerifierObj.Config().IsDependencyAnalysisEnabled())
}

// builtinDomainsContributorAbsolutePath mirrors File.toURI.toURL: an absolute file path.
func builtinDomainsContributorAbsolutePath(filepath string) string {
	p := rt.NewPath(filepath)
	return p.ToAbsolutePath().String()
}

// BuiltinDomainsContributorObjT is the companion object of BuiltinDomainsContributor.
type BuiltinDomainsContributorObjT struct {
	programCache *builtinDomainsProgramCache
}

var BuiltinDomainsContributorObj = &BuiltinDomainsContributorObjT{
	programCache: &builtinDomainsProgramCache{entries: map[string]builtinDomainsProgramCacheEntry{}},
}

/* Parsed source programs, keyed by URL. Parsing and type-checking them is expensive and the resulting
 * (immutable) programs are identical for each verification run, so they are shared across runs and verifiers.
 * Each entry also records the source's modification time (if it is a file), such that changes to
 * user-provided axiomatisation files are picked up.
 */
type builtinDomainsProgramCache struct {
	mu      sync.Mutex
	entries map[string]builtinDomainsProgramCacheEntry
}

type builtinDomainsProgramCacheEntry struct {
	modified int64
	program  *silver.Program
}

func (o *BuiltinDomainsContributorObjT) lastModified(u *url.URL) int64 {
	if u.Scheme == "file" {
		if fi, err := os.Stat(u.Path); err == nil {
			return fi.ModTime().UnixMilli()
		}
		return 0
	}
	return 0
}

// LoadProgramFromUrl loads (and caches) the source program of url.
func (o *BuiltinDomainsContributorObjT) LoadProgramFromUrl(u *url.URL, attachDependencyAnalysisInfo bool) *silver.Program {
	rt.Assert(u != nil, func() string { return "Unexpectedly found sourceUrl == null" })

	modified := o.lastModified(u)

	/* The translated program differs depending on whether dependency analysis infos are attached, hence the cache key
	 * has to distinguish the two cases. */
	key := fmt.Sprintf("%s#%t", u.String(), attachDependencyAnalysisInfo)
	c := o.programCache
	c.mu.Lock()
	defer c.mu.Unlock()
	if cached, ok := c.entries[key]; ok && cached.modified == modified {
		return cached.program
	}
	prog := o.parseProgramFromUrl(u, attachDependencyAnalysisInfo)
	c.entries[key] = builtinDomainsProgramCacheEntry{modified: modified, program: prog}
	return prog
}

func (o *BuiltinDomainsContributorObjT) parseProgramFromUrl(u *url.URL, attachDependencyAnalysisInfo bool) *silver.Program {
	// Paths.pathFromResource yields the path of the entry inside the jar for a bundled resource.
	var fromPath *rt.Path
	if u.Scheme == builtinDomainsContributorResourceScheme {
		fromPath = rt.NewPath(u.Path)
	} else {
		fromPath = silver.Paths.PathFromResource(u)
	}

	// scala.io.Source.fromURL(url) opens the source outside the try: its exceptions are not rewritten.
	var source io.ReadCloser
	var openErr error
	if u.Scheme == builtinDomainsContributorResourceScheme {
		source, openErr = smtLib2PreambleReaderResources.Open("resources" + u.Path)
	} else {
		source, openErr = os.Open(u.Path)
	}
	if openErr != nil {
		panic(rt.NewFileNotFoundException(u.Path, openErr))
	}

	content := rt.TryCatch(func() string {
		b, err := io.ReadAll(source)
		if err != nil {
			panic(rt.NewIOException(err.Error()))
		}
		return rt.DecodeUTF8(b)
	}, func(e error) (string, bool) {
		var ioe *rt.IOException
		var rte *rt.RuntimeException
		if errors.As(e, &ioe) || errors.As(e, &rte) {
			panic(rt.NewRuntimeException(fmt.Sprintf("Could not read from %s. Exception: %s", u.String(), rt.Str(e))))
		}
		return "", false
	}, func() { _ = source.Close() })

	fp := silver.NewFastParser()
	parsedProgram := fp.Parse(content, fromPath, rt.None[*silver.SilverPluginManager](), silver.DiskLoaderObj, true)
	rt.Assert(len(parsedProgram.Errors()) == 0, func() string {
		return fmt.Sprintf("Unexpected parsing errors: %s", rt.Str(parsedProgram.Errors()))
	})

	resolver := silver.NewResolver(parsedProgram)
	resolved := resolver.Run(false).Get()
	translator := silver.NewTranslator(resolved, attachDependencyAnalysisInfo)
	program := translator.Translate().Get()

	return program
}

// builtinDomainsContributorResourceScheme marks URLs of files bundled with the program, which the JVM
// version finds in its jar.
const builtinDomainsContributorResourceScheme = "resource"

// builtinDomainsContributorResource is getClass.getResource(resource) for an absolute resource name:
// it yields nil if the resource does not exist.
func builtinDomainsContributorResource(resource string) *url.URL {
	f, err := smtLib2PreambleReaderResources.Open("resources" + resource)
	if err != nil {
		return nil
	}
	_ = f.Close()
	return &url.URL{Scheme: builtinDomainsContributorResourceScheme, Path: resource}
}

// BuiltinDomainAwareSymbolConverter extends DefaultSymbolConverter.
type BuiltinDomainAwareSymbolConverter struct {
	DefaultSymbolConverterBase
	sourceDomainName  string
	targetSortFactory func([]Sort) Sort
}

func NewBuiltinDomainAwareSymbolConverter(sourceDomainName string, targetSortFactory func([]Sort) Sort) *BuiltinDomainAwareSymbolConverter {
	x := &BuiltinDomainAwareSymbolConverter{sourceDomainName: sourceDomainName, targetSortFactory: targetSortFactory}
	x.InitSelf(x)
	x.InitDefaultSymbolConverter()
	return x
}

func (c *BuiltinDomainAwareSymbolConverter) ToSort(typ silver.Type) Sort {
    if c.sourceBuiltinAware!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source BuiltinDomainAwareSymbolConverter native entry held"})}
	if dt, ok := typ.(*silver.DomainType); ok && dt.DomainName() == c.sourceDomainName {
		return c.targetSortFactory(rt.Map1(dt.TypVarsMap().Values(), c.ToSort))
	}
	return c.DefaultSymbolConverterBase.ToSort(typ)
}
