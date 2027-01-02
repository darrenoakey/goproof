// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/frontend/Parser.scala,
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 (blob ab0ee702c0973421dd217eab6fb624625cd20340).
package frontend

import (
	"context"
	"crypto/md5"
	"fmt"
	"log/slog"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/antlr4-go/antlr/v4"

	parserast "gobra-direct/ast/frontend"
	gobra "gobra-direct/frontend/antlr"
	"gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/reporting"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

// ParseSuccessResult retains the original sources, not the preprocessed ones.
type ParseSuccessResult struct {
	Sources []Source
	Package *parserast.PPackage
}

// ParseResult is either the parser errors or the original sources and parsed package.
type ParseResult = util.Either[[]*reporting.ParserError, ParseSuccessResult]
type parserResult[T any] = util.Either[[]*reporting.ParserError, T]

// PreprocessedSources is the input shared between the two stages of a parse job.
type PreprocessedSources = []Source

// ImportToPkgInfoOrErrorMap retains import order and duplicate targets until the jobs are added.
type ImportToPkgInfoOrErrorMap = []importToPkgInfoOrError

type importToPkgInfoOrError struct {
	pkg    AbstractPackage
	result parserResult[importedPackageSources]
}

type importedPackageSources struct {
	sources []Source
	info    *PackageInfo
}

// ParseManager manages parse jobs for the requested package and discovered imports.
type ParseManager struct {
	config         Config
    sourcePackageInputs bool
	resolver       PackageResolver
	resolverConfig ResolverConfig
	manager        *util.TaskManager[AbstractPackage, PreprocessedSources, ParseResult]
}

// NewParseManager requires the resource-initialized package resolver that Scala holds in its singleton.
func NewParseManager(config Config, executor util.GobraExecutionContext, resolver PackageResolver) *ParseManager {
    return newParseManagerWithProducerJoin(config,executor,resolver,nil)
}
// Actual source ParseManager uses the selected pipeline's existing
// parent producer reservation for imported and root TaskManager jobs.
func newParseManagerWithProducerJoin(config Config,executor util.GobraExecutionContext,resolver PackageResolver,reserve func()func()) *ParseManager{
    var manager *util.TaskManager[AbstractPackage,PreprocessedSources,ParseResult]
    if reserve==nil{manager=util.NewTaskManager[AbstractPackage,PreprocessedSources,ParseResult](config.ParseAndTypeCheckMode,executor)}else{manager=util.NewTaskManagerWithProducerJoin[AbstractPackage,PreprocessedSources,ParseResult](config.ParseAndTypeCheckMode,executor,reserve)}
	return &ParseManager{
		config:   config,
        sourcePackageInputs:reserve!=nil,
		resolver: resolver,
		resolverConfig: ResolverConfig{
			ProjectRoot: config.ProjectRoot, ModuleName: config.ModuleName,
			IncludeDirs: config.IncludeDirs, OnlyFilesWithHeader: config.OnlyFilesWithHeader,
		},
		manager: manager,
	}
}

// Parse enqueues the package. The returned future may not complete in Lazy mode until execution is triggered.
func (m *ParseManager) Parse(pkgInfo *PackageInfo) *util.Future[ParseResult] {
	pkg := RegularPackage{ID: pkgInfo.ID()}
	// ParseInfoJob.pkgSources is a Scala lazy val: an exception
	// leaves its initializer eligible to run again.
	var pkgSources rt.Lazy[[]Source]
	job := m.newParseJob(pkgInfo, func() []Source {
		return pkgSources.Get(func() []Source { return m.packageInputs(pkgInfo) })
	}, false)
	m.manager.AddIfAbsent(pkg, job)
	return job.GetFuture()
}

func (m *ParseManager) packageInputs(pkgInfo *PackageInfo) []Source {
    if m.sourcePackageInputs{return m.config.RequireScopedSourcePackageInputs(pkgInfo)}
	// Config's Go map uses pointers, while Scala PackageInfo equality is by ID.
	for info, sources := range m.config.PackageInfoInputMap {
		if pkgInfo.Equals(info) {
			return sources
		}
	}
	// Scala PackageInfo inherits Object.toString: class name and unsigned
	// hexadecimal hashCode. Its HashCode is the Objects.hash(id) value.
	panic(rt.NewNoSuchElementException(fmt.Sprintf("key not found: viper.gobra.frontend.PackageInfo@%x", uint32(pkgInfo.HashCode()))))
}

type importErrorFactory func(string) []*reporting.ParserError

func (m *ParseManager) getImports(pkgInfo *PackageInfo, nodes parserast.SourceProgramImportsVector, pom *parserast.PositionManager) ImportToPkgInfoOrErrorMap {
	type pendingImport struct {
		target   AbstractImport
		errorFor importErrorFactory
	}
	pending := make([]pendingImport, 0, nodes.Len()+1)
	for _, node := range nodes.Values() {
		errorFor := func(text string) []*reporting.ParserError { return translateParserMessage(pom, node, text) }
		pending = append(pending, pendingImport{RegularImport{ImportPath: node.ImportPath()}, errorFor})
	}
	if !pkgInfo.IsBuiltIn {
		pending = append(pending, pendingImport{BuiltInImport{}, func(text string) []*reporting.ParserError {
			errs := []*reporting.ParserError{reporting.NewParserError(text, nil)}
			// Scala evaluates err.head.position.get.file before reporting.
			reportParserErrors(m.config, parserErrorFile(errs[0]), errs)
			return errs
		}})
	}
	imports := make(ImportToPkgInfoOrErrorMap, len(pending))
	for i, imp := range pending {
		imports[i] = m.resolveImport(imp.target, imp.errorFor)
	}
	return imports
}

func (m *ParseManager) resolveImport(target AbstractImport, errorFor importErrorFactory) importToPkgInfoOrError {
	pkg := m.resolver.GetAbstractPackage(target, m.resolverConfig)
	resolved, err := m.resolver.ResolveSources(target, m.resolverConfig)
	if err != nil {
		return importToPkgInfoOrError{pkg, parserLeft[importedPackageSources](errorFor(err.Error()))}
	}
	if len(resolved) == 0 {
		errs := errorFor(fmt.Sprintf("No source files for package '%s' found", target))
		return importToPkgInfoOrError{pkg, parserLeft[importedPackageSources](errs)}
	}
	sources := make([]Source, len(resolved))
	for i, result := range resolved {
		sources[i] = result.Source
	}
	if errs, info := GetPackageInfo(sources[0], m.config.ProjectRoot); errs != nil {
		return importToPkgInfoOrError{pkg, parserLeft[importedPackageSources](errs)}
	} else {
		return importToPkgInfoOrError{pkg, parserRight(importedPackageSources{sources, info})}
	}
}

func (m *ParseManager) getImportsForPackage(preprocessed PreprocessedSources, pkgInfo *PackageInfo) ImportToPkgInfoOrErrorMap {
	// Get all preambles first. Files with parse errors contribute no imports.
	preambles := make([]*parserast.PPreamble, 0, len(preprocessed))
	for _, source := range preprocessed {
		result := processPreamble(source, m.config)
		if !result.IsLeft {
			preambles = append(preambles, result.Right)
		}
	}
	var imports ImportToPkgInfoOrErrorMap
	for _, preamble := range preambles {
		imports = append(imports, m.getImports(pkgInfo, preamble.Imports, preamble.Positions)...)
	}
	return imports
}

// pkgSources is the already-lazy root input accessor, or the already
// supplied strict vector accessor of a ParseSourcesJob.
func (m *ParseManager) newParseJob(info *PackageInfo, pkgSources func() []Source, specOnly bool) *util.Job[PreprocessedSources, ParseResult] {
	var preambleParsingDurationMs int64
	precompute := func() PreprocessedSources {
		preprocessed := preprocess(pkgSources(), m.config)
		start := time.Now().UnixMilli()
		imports := m.getImportsForPackage(preprocessed, info)
		preambleParsingDurationMs = time.Now().UnixMilli() - start
		for _, imported := range imports {
			m.addImportJob(imported)
		}
		return preprocessed
	}
	compute := func(preprocessed PreprocessedSources) ParseResult {
		return m.computePackage(preprocessed, pkgSources, info, specOnly, preambleParsingDurationMs)
	}
	return util.NewJob(precompute, compute)
}

func (m *ParseManager) addImportJob(imported importToPkgInfoOrError) {
	if imported.result.IsLeft {
		job := util.NewJob(func() PreprocessedSources { return []Source{} }, func(PreprocessedSources) ParseResult {
			return parserLeft[ParseSuccessResult](imported.result.Left)
		})
		m.manager.AddIfAbsent(imported.pkg, job)
		return
	}
	resolved := imported.result.Right
	rt.Require(len(resolved.sources) != 0, nil)
	m.manager.AddIfAbsent(imported.pkg, m.newParseJob(resolved.info, func() []Source { return resolved.sources }, true))
}

func (m *ParseManager) computePackage(preprocessed PreprocessedSources, original func() []Source, info *PackageInfo, specOnly bool, preambleMs int64) ParseResult {
	// No synchronization with the results of imported packages here.
	start := time.Now().UnixMilli()
	parsed := parseSources(preprocessed, info, specOnly, m.config)
	if parsed.IsLeft {
		return parserLeft[ParseSuccessResult](parsed.Left)
	}
	postprocessed := postprocess(parserRight(ParseSuccessResult{preprocessed, parsed.Right}), specOnly, m)
	if postprocessed.IsLeft {
		return postprocessed
	}
	parserTrace(func() string {
		ms := time.Now().UnixMilli() - start
		return fmt.Sprintf("parsing %s done (took %.1fs; parsing preamble overhead is %.1f%%)", info.ID(), float32(ms)/1000, 100*float32(preambleMs)/float32(ms))
	})
	return parserRight(ParseSuccessResult{original(), postprocessed.Right.Package})
}

// GetResults returns the results of all discovered jobs by their resolver keys.
func (m *ParseManager) GetResults() *util.Future[map[AbstractPackage]ParseResult] {
	return m.manager.GetAllResultsWithKeys()
}

// Parse parses the root and imports. Only root failure becomes a verifier failure at this stage.
func Parse(config Config, pkgInfo *PackageInfo, executor util.GobraExecutionContext, resolver PackageResolver) reporting.IntermediateVerifierResult[map[AbstractPackage]ParseResult] {
    return parseWithProducerJoin(config,pkgInfo,executor,resolver,nil)
}
// ParseWithProducerJoin is the actual selected parser source entry.
// No alternate parser, guessed result or cache key. The caller owns the
// exact open pipeline parent for all discovered jobs and result maps.
func ParseWithProducerJoin(config Config,pkgInfo *PackageInfo,executor util.GobraExecutionContext,resolver PackageResolver,reserve func()func()) reporting.IntermediateVerifierResult[map[AbstractPackage]ParseResult]{
    if reserve==nil{util.Violation("scoped parser requires its actual producer owner")}
    return parseWithProducerJoin(config,pkgInfo,executor,resolver,reserve)
}
func parseWithProducerJoin(config Config,pkgInfo *PackageInfo,executor util.GobraExecutionContext,resolver PackageResolver,reserve func()func()) reporting.IntermediateVerifierResult[map[AbstractPackage]ParseResult]{
	m := newParseManagerWithProducerJoin(config, executor, resolver,reserve)
	m.Parse(pkgInfo)
	return reporting.IntermediateVerifierResult[map[AbstractPackage]ParseResult]{Value: util.MapFutureWithProducerJoin(executor, m.GetResults(), func(results map[AbstractPackage]ParseResult) util.Either[reporting.NegativeVerifierResult, map[AbstractPackage]ParseResult] {
		root, ok := results[RegularPackage{ID: pkgInfo.ID()}]
		if !ok {
			util.Violation(fmt.Sprintf("No parse result for package '%v' found", pkgInfo))
		}
		if root.IsLeft {
			errs := make([]reporting.VerifierError, len(root.Left))
			for i, err := range root.Left {
				errs[i] = err
			}
			return util.Either[reporting.NegativeVerifierResult, map[AbstractPackage]ParseResult]{IsLeft: true, Left: reporting.NewFailure(errs)}
		}
		return util.Either[reporting.NegativeVerifierResult, map[AbstractPackage]ParseResult]{Right: results}
	},reserve)}
}

func preprocess(input []Source, config Config) PreprocessedSources {
	sources := make(PreprocessedSources, len(input))
	for i, source := range input {
		sources[i] = Gobrafy(source)
	}
	for _, source := range sources {
		config.Reporter.Report(reporting.NewPreprocessedInputMessage(source.Name(), source.SourceContent))
	}
	return sources
}

// Scala-logging evaluates the trace message only when trace is enabled.
func parserTrace(message func() string) {
	ctx := context.Background()
	logger := slog.Default()
	const trace = slog.LevelDebug - 4
	if logger.Enabled(ctx, trace) {
		logger.Log(ctx, trace, message())
	}
}

func parserLeft[T any](errs []*reporting.ParserError) parserResult[T] {
	return parserResult[T]{IsLeft: true, Left: errs}
}

func parserRight[T any](value T) parserResult[T] { return parserResult[T]{Right: value} }

func translateParserMessage(pom *parserast.PositionManager, node parserast.PNode, text string) []*reporting.ParserError {
	return parserast.TranslateMessages(pom, sourcebase.MessageOf(node, text, sourcebase.Error, true), reporting.NewParserError)
}

func parserErrorFile(err *reporting.ParserError) *rt.Path {
	position := err.Position()
	if position == nil {
		panic(rt.NewNoSuchElementException("None.get"))
	}
	return position.File()
}

func reportParserErrors(config Config, path *rt.Path, errs []*reporting.ParserError) {
	config.Reporter.Report(reporting.NewParserErrorMessage(path, errs))
}

func processPreamble(source Source, config Config) parserResult[*parserast.PPreamble] {
	parse := func() parserResult[*parserast.PPreamble] {
		return parseRule[*parserast.PPreamble](source, newParserPositionManager(), true, (*gobra.GobraParser).Preamble)
	}
	if !config.CacheParserAndTypeChecker {
		return parse()
	}
	result, hit := preambleCache.computeIfAbsent(getPreambleCacheKey(source), parse)
	if !hit {
		parserTrace(func() string {
			if result.IsLeft {
				return fmt.Sprintf("No cache hit for Left(Vector(%s))'s preamble", parserErrorList(result.Left, ", "))
			}
			return fmt.Sprintf("No cache hit for Right(%s)'s preamble", result.Right.PackageClause.ID.Name)
		})
	}
	return result
}

func postprocess(result ParseResult, specOnly bool, manager *ParseManager) ParseResult {
	if result.IsLeft {
		return result
	}
	input := result.Right
	postprocessors := []Postprocessor{
		importPostprocessor{PRewriter{Positions: input.Package.Positions.Positions}, manager},
		terminationMeasurePostprocessor{PRewriter{Positions: input.Package.Positions.Positions}, specOnly},
	}
	pkg := input.Package
	for _, postprocessor := range postprocessors {
		next := postprocessor.postprocess(pkg)
		if next.IsLeft {
			return parserLeft[ParseSuccessResult](next.Left)
		}
		pkg = next.Right
	}
	return parserRight(ParseSuccessResult{input.Sources, pkg})
}

// SourceCacheKey hashes a source's name and content for the preamble cache.
type SourceCacheKey = string

// PackageCacheKey hashes all source names and contents, package info, and specOnly.
type PackageCacheKey = string

// Cache whole packages, not programs: avoid copying position mappings and preserve
// the package identity used by the type check cache.
var preambleCache parserCache[*parserast.PPreamble]
var packageCache parserCache[*parserast.PPackage]

type parserCache[T any] struct {
	mu      sync.RWMutex // clear must not split a compute-if-absent operation
	entries sync.Map
}
type parserCacheEntry[T any] struct {
	mu     sync.Mutex
	ready  bool
	result parserResult[T]
}

func (c *parserCache[T]) computeIfAbsent(key string, compute func() parserResult[T]) (parserResult[T], bool) {
	c.mu.RLock()
	defer c.mu.RUnlock()
	candidate := new(parserCacheEntry[T])
	for {
		value, _ := c.entries.LoadOrStore(key, candidate)
		entry := value.(*parserCacheEntry[T])
		if result, hit, ok := c.computeEntry(key, entry, compute); ok {
			return result, hit
		}
	}
}

func (c *parserCache[T]) computeEntry(key string, entry *parserCacheEntry[T], compute func() parserResult[T]) (result parserResult[T], hit, ok bool) {
	entry.mu.Lock()
	defer entry.mu.Unlock()
	if entry.ready {
		return entry.result, true, true
	}
	if current, _ := c.entries.Load(key); current != entry {
		return result, false, false
	}
	defer func() {
		if !entry.ready {
			c.entries.CompareAndDelete(key, entry)
		}
	}()
	entry.result = compute()
	entry.ready = true
	return entry.result, false, true
}

func (c *parserCache[T]) clear() {
	c.mu.Lock()
	defer c.mu.Unlock()
	c.entries.Clear()
}

func getPreambleCacheKey(source Source) SourceCacheKey {
	return fmt.Sprintf("%x", md5.Sum([]byte(source.Name()+source.SourceContent())))
}

func getPackageCacheKey(sources []Source, info *PackageInfo, specOnly bool) PackageCacheKey {
	var key strings.Builder
	for _, source := range sources {
		key.WriteString(source.Name())
		key.WriteString(source.SourceContent())
	}
	key.WriteString(strconv.FormatInt(int64(info.HashCode()), 10))
	if specOnly {
		key.WriteByte('1')
	} else {
		key.WriteByte('0')
	}
	return fmt.Sprintf("%x", md5.Sum([]byte(key.String())))
}

// FlushCache invalidates both the preamble and entire-package parse caches.
func FlushCache() {
	preambleCache.clear()
	packageCache.clear()
}

func parseSources(sources []Source, info *PackageInfo, specOnly bool, config Config) parserResult[*parserast.PPackage] {
	parse := func() parserResult[*parserast.PPackage] { return parseSourcesUncached(sources, info, specOnly, config) }
	if !config.CacheParserAndTypeChecker {
		return parse()
	}
	result, hit := packageCache.computeIfAbsent(getPackageCacheKey(sources, info, specOnly), parse)
	if !hit {
		parserTrace(func() string {
			return fmt.Sprintf("No cache hit for package %s's parse AST)", info.ID())
		})
	}
	return result
}

func parseSourcesUncached(sources []Source, info *PackageInfo, specOnly bool, config Config) parserResult[*parserast.PPackage] {
	pom := newParserPositionManager()
    // Source sources.map(parseSource) finishes before partitionMap.
    parsedPrograms:=make([]parserResult[*parserast.PProgram],len(sources))
    for i,source:=range sources {
        parsedPrograms[i]=parsePackageSource(source,pom,specOnly,config)
    }
    var programValues []*parserast.PProgram
    var errorGroups [][]*reporting.ParserError
    for _,result:=range parsedPrograms {
        if result.IsLeft { errorGroups=append(errorGroups,result.Left) } else {
            programValues=append(programValues,result.Right)
        }
    }
    // partitionMap creates the actual programs Vector even when errors
    // exist. checkPackageInfo preserves this cell; makePackage retains it.
    programs:=parserast.NewSourcePackageProgramsVectorFromBuilderResult(programValues)
    var errs []*reporting.ParserError
    if len(errorGroups)==0 {
        errs=checkPackageInfo(programs,info,pom)
        if len(errs)==0 { return parserRight(makeParsedPackage(programs,info,pom)) }
    } else {
        for _,group:=range errorGroups { errs=append(errs,group...) }
    }
	// Files are reported in the order of their first error, since Go's map order is random.
	type fileErrors struct {
		path *rt.Path
		errs []*reporting.ParserError
	}
	var grouped []*fileErrors
	for _, err := range errs {
		path := parserErrorFile(err)
		i := slices.IndexFunc(grouped, func(group *fileErrors) bool { return group.path.Equals(path) })
		if i < 0 {
			i = len(grouped)
			grouped = append(grouped, &fileErrors{path: path})
		}
		grouped[i].errs = append(grouped[i].errs, err)
	}
	for _, group := range grouped {
		reportParserErrors(config, group.path, group.errs)
	}
	return parserLeft[*parserast.PPackage](errs)
}

func parsePackageSource(source Source, pom *parserast.PositionManager, specOnly bool, config Config) parserResult[*parserast.PProgram] {
	result := parseRule[*parserast.PProgram](source, pom, specOnly, (*gobra.GobraParser).SourceFile)
	if !result.IsLeft {
		config.Reporter.Report(NewParsedInputMessage(source.Name(), func() *parserast.PProgram { return result.Right }))
		return result
	}
	var nonPositioned []*reporting.ParserError
	for _, err := range result.Left {
		if err.Position() == nil {
			nonPositioned = append(nonPositioned, err)
		}
	}
	if len(nonPositioned) != 0 {
		panic(rt.NewException("ANTLR threw unexpected errors" + parserErrorList(nonPositioned, ",")))
	}
	return result
}

func parserErrorList(errs []*reporting.ParserError, sep string) string {
	messages := make([]string, len(errs))
	for i, err := range errs {
		messages[i] = err.String()
	}
	return strings.Join(messages, sep)
}

func checkPackageInfo(programs parserast.SourcePackageProgramsVector, info *PackageInfo, pom *parserast.PositionManager) []*reporting.ParserError {
	rt.Require(programs.Len() != 0, nil)
	var messages []parserast.PositionMessage
	for _, program := range programs.Values() {
		clause := program.PackageClause
		if name := clause.ID.Name; name != info.Name {
			messages = append(messages, sourcebase.ErrorMessage(clause, fmt.Sprintf("Files have differing package clauses, expected %s but got %s", info.Name, name), true)...)
		}
	}
	return parserast.TranslateMessages(pom, messages, reporting.NewParserError)
}

func makeParsedPackage(programs parserast.SourcePackageProgramsVector, info *PackageInfo, pom *parserast.PositionManager) *parserast.PPackage {
	rewriter := PRewriter{Positions: pom.Positions}
	clause := rewriter.DeepClone(programs.At(0).PackageClause).(*parserast.PPackageClause)
	pkg := parserast.Init(&parserast.PPackage{PackageClause: clause, Programs: programs, Positions: pom, Info: info})
	return sourcebase.DupPos(pom.Positions, clause, pkg)
}

func newParserPositionManager() *parserast.PositionManager {
	return &parserast.PositionManager{
		Messaging: sourcebase.Messaging{Positions: parserast.NewFrontendPositions()},
		ToPath:     func(source sourcebase.ContentSource) *rt.Path { return (TransformableSource{source}).ToPath() },
	}
}

func parserSpecOnly(option []bool) bool {
	if len(option) > 1 {
		panic("expected at most one specOnly argument")
	}
	return len(option) == 1 && option[0]
}

// ParseProgram parses a source file, including its package clause.
func ParseProgram(source Source, specOnly ...bool) parserResult[*parserast.PProgram] {
	return parseRule[*parserast.PProgram](source, newParserPositionManager(), parserSpecOnly(specOnly), (*gobra.GobraParser).SourceFile)
}

// ParseMember parses a member using the member grammar rule.
func ParseMember(source Source, specOnly ...bool) parserResult[[]parserast.PMember] {
	return parseRule[[]parserast.PMember](source, newParserPositionManager(), parserSpecOnly(specOnly), (*gobra.GobraParser).Member)
}

// ParseStmt parses one statement using the stmtOnly grammar rule.
func ParseStmt(source Source) parserResult[parserast.PStatement] {
	return parseRule[parserast.PStatement](source, newParserPositionManager(), false, (*gobra.GobraParser).StmtOnly)
}

// ParseExpr parses one expression using the exprOnly grammar rule.
func ParseExpr(source Source) parserResult[parserast.PExpression] {
	return parseRule[parserast.PExpression](source, newParserPositionManager(), false, (*gobra.GobraParser).ExprOnly)
}

// ParseImportDecl parses an import declaration using the importDecl grammar rule.
func ParseImportDecl(source Source) parserResult[[]parserast.PImport] {
	return parseRule[[]parserast.PImport](source, newParserPositionManager(), false, (*gobra.GobraParser).ImportDecl)
}

// ParseType parses one type using the typeOnly grammar rule.
func ParseType(source Source) parserResult[parserast.PType] {
	return parseRule[parserast.PType](source, newParserPositionManager(), false, (*gobra.GobraParser).TypeOnly)
}

// Postprocessor is a positioned AST rewrite that may produce parser errors.
type Postprocessor interface {
	postprocess(*parserast.PPackage) parserResult[*parserast.PPackage]
}

type importPostprocessor struct {
	PRewriter
	manager *ParseManager
}

func (p importPostprocessor) postprocess(pkg *parserast.PPackage) parserResult[*parserast.PPackage] {
	var failedNodes []*reporting.ParserError
	resolveImports := func(term any) (any, bool) {
		n, ok := term.(*parserast.PImplicitQualifiedImport)
		if !ok {
			return term, true // Scala's catch-all Some(n) succeeds.
		}
		qualifier, err := p.manager.resolver.GetQualifier(n, p.manager.resolverConfig)
		if err != nil {
			text := fmt.Sprintf("Explicit qualifier could not be derived (reason: '%s')", err)
			errs := translateParserMessage(pkg.Positions, n, text)
			reportParserErrors(p.manager.config, parserErrorFile(errs[0]), errs)
			failedNodes = append(failedNodes, errs...)
			return nil, false // Scala returns None; attempt retains n without a rewriting callback.
		}
		id := sourcebase.DupPos(p.Positions, n, parserast.Init(&parserast.PIdnDef{Name: qualifier}))
		return parserast.Init(&parserast.PExplicitQualifiedImport{Qualifier: id, Path: n.Path, Pres: n.Pres}), true
	}
	programs := make([]*parserast.PProgram, pkg.Programs.Len())
	for i, program := range pkg.Programs.Values() {
		imports := p.topDown(program.Imports, resolveImports).(parserast.SourceProgramImportsVector)
		programs[i] = positionedProgram(p.Positions, program, imports, program.Declarations)
	}
	updated := positionedPackage(p.Positions, pkg, parserast.NewSourcePackageProgramsVectorFromMapped(programs))
	if len(failedNodes) != 0 {
		return parserLeft[*parserast.PPackage](failedNodes)
	}
	return parserRight(updated)
}

type terminationMeasurePostprocessor struct {
	PRewriter
	specOnly bool
}

func (p terminationMeasurePostprocessor) postprocess(pkg *parserast.PPackage) parserResult[*parserast.PPackage] {
	if !p.specOnly {
		return parserRight(pkg)
	}
	programs := make([]*parserast.PProgram, pkg.Programs.Len())
	for i, program := range pkg.Programs.Values() {
		// Stop at any member; in particular, don't rewrite interface method specs.
		decls := p.allTopDown(program.Declarations, p.replaceMember).(parserast.SourceProgramDeclarationsVector)
		programs[i] = positionedProgram(p.Positions, program, program.Imports, decls)
	}
	return parserRight(positionedPackage(p.Positions, pkg, parserast.NewSourcePackageProgramsVectorFromMapped(programs)))
}

func (p terminationMeasurePostprocessor) replaceMember(term any) (any, bool) {
	switch n := term.(type) {
	case *parserast.PFunctionDecl:
		return parserast.Init(&parserast.PFunctionDecl{Id: n.Id, Args: n.Args, Result: n.Result, Spec: p.replaceSpec(n.Spec), Body: n.Body}), true
	case *parserast.PMethodDecl:
		return parserast.Init(&parserast.PMethodDecl{Id: n.Id, Receiver: n.Receiver, Args: n.Args, Result: n.Result, Spec: p.replaceSpec(n.Spec), Body: n.Body}), true
	case parserast.PMember:
		return n, true
	default:
		return nil, false
	}
}

func (p terminationMeasurePostprocessor) replaceSpec(spec *parserast.PFunctionSpec) *parserast.PFunctionSpec {
	measures := make([]parserast.PTerminationMeasure, spec.TerminationMeasures.Len())
	for i, measure := range spec.TerminationMeasures.Values() {
		if n, ok := measure.(*parserast.PTupleTerminationMeasure); ok {
			measure = sourcebase.DupPos(p.Positions, n, parserast.Init(&parserast.PWildcardMeasure{Cond: n.Cond}))
		}
		measures[i] = measure
	}
	return parserast.Init(&parserast.PFunctionSpec{
		Clauses: spec.Clauses, TerminationMeasures: parserast.NewSourceFunctionSpecMeasuresVectorFromBuilderResult(measures), BackendAnnotations: spec.BackendAnnotations,
		IsPure: spec.IsPure, IsTrusted: spec.IsTrusted, IsOpaque: spec.IsOpaque, IsAtomic: spec.IsAtomic,
		OpensInvs: spec.OpensInvs, MayBeUsedInInit: spec.MayBeUsedInInit,
	})
}

func positionedProgram(positions *sourcebase.Positions, prog *parserast.PProgram, imports parserast.SourceProgramImportsVector, decls parserast.SourceProgramDeclarationsVector) *parserast.PProgram {
	updated := parserast.Init(&parserast.PProgram{
		PackageClause: prog.PackageClause, PkgInvariants: prog.PkgInvariants, Imports: imports,
		Friends: prog.Friends, Declarations: decls,
	})
	return sourcebase.DupPos(positions, prog, updated)
}

func positionedPackage(positions *sourcebase.Positions, pkg *parserast.PPackage, programs parserast.SourcePackageProgramsVector) *parserast.PPackage {
	updated := parserast.Init(&parserast.PPackage{PackageClause: pkg.PackageClause, Programs: programs, Positions: pkg.Positions, Info: pkg.Info})
	return sourcebase.DupPos(positions, pkg, updated)
}

type predicateNames = map[string]struct{}

// Parser.scala declares two independent retrying lazy vals. Neither
// function-predicate lookup nor method-predicate lookup initializes the other.
var builtInFPredicateNames rt.Lazy[predicateNames]
var builtInMPredicateNames rt.Lazy[predicateNames]

func getBuiltInFPredicateNames() predicateNames {
	return builtInFPredicateNames.Get(func() predicateNames {
		names := make(predicateNames)
		for _, member := range base.BuiltInMembers() {
			if tag, ok := member.(base.BuiltInFPredicateTag); ok {
				names[tag.Identifier()] = struct{}{}
			}
		}
		return names
	})
}

func getBuiltInMPredicateNames() predicateNames {
	return builtInMPredicateNames.Get(func() predicateNames {
		names := make(predicateNames)
		for _, member := range base.BuiltInMembers() {
			if tag, ok := member.(base.BuiltInMPredicateTag); ok {
				names[tag.Identifier()] = struct{}{}
			}
		}
		return names
	})
}

type predicateConstructorRewriter struct {
	PRewriter
	localFPreds, localMPreds predicateNames
	isLocalAdtClause        func(typeName, clauseName string) bool
}

// RewritePredicateConstructors resolves each ambiguous literal before type checking.
// Imported fpredicate names are looked up per file because qualifiers are file-scoped.
func RewritePredicateConstructors(pkg *parserast.PPackage, localFPredicateNames, localMPredicateNames map[string]struct{}, importedFPredicatesFor func(*parserast.PProgram) map[string]map[string]struct{}, isLocalAdtClause func(typeName, clauseName string) bool, positions *sourcebase.Positions) *parserast.PPackage {
	p := predicateConstructorRewriter{PRewriter{Positions: positions}, localFPredicateNames, localMPredicateNames, isLocalAdtClause}
	programs := make([]*parserast.PProgram, pkg.Programs.Len())
	for i, prog := range pkg.Programs.Values() {
		importedFPreds := importedFPredicatesFor(prog)
		resolveAmbiguousLiterals := func(term any) (any, bool) { return p.resolve(term, importedFPreds), true }
		decls := p.topDown(prog.Declarations, resolveAmbiguousLiterals).(parserast.SourceProgramDeclarationsVector)
		programs[i] = positionedProgram(positions, prog, prog.Imports, decls)
	}
	return positionedPackage(positions, pkg, parserast.NewSourcePackageProgramsVectorFromMapped(programs))
}

func (p predicateConstructorRewriter) resolve(term any, importedFPreds map[string]predicateNames) any {
	n, ok := term.(*parserast.PCompositeLitOrPredConstructor)
	if !ok {
		return term
	}
	if p.shouldRewrite(n.Typ, n.Lit, importedFPreds) {
		pred := parserast.Init(&parserast.PPredConstructor{Id: p.buildBase(n.Typ), Args: predicateConstructorArgs(n.Lit)})
		return sourcebase.DupPos(p.Positions, n, pred)
	}
	literal := parserast.Init(&parserast.PCompositeLit{Typ: n.Typ, Lit: n.Lit})
	return sourcebase.DupPos(p.Positions, n, literal)
}

func predicateLiteralHasKey(lit *parserast.PLiteralValue) bool {
	for _, elem := range lit.Elems.Values() {
		if elem.Key.IsDefined() {
			return true
		}
	}
	return false
}

func predicateLiteralHasBlank(lit *parserast.PLiteralValue) bool {
	for _, elem := range lit.Elems.Values() {
		if elem.Key.IsDefined() {
			continue
		}
		if exp, ok := elem.Exp.(*parserast.PExpCompositeVal); ok {
			if _, blank := exp.Exp.(*parserast.PBlankIdentifier); blank {
				return true
			}
		}
	}
	return false
}

func (p predicateConstructorRewriter) shouldRewrite(typ parserast.PLiteralType, lit *parserast.PLiteralValue, importedFPreds map[string]predicateNames) bool {
	if predicateLiteralHasKey(lit) {
		return false // keyed elements are never predicate arguments
	}
	switch base := typ.(type) {
	case *parserast.PNamedOperand:
		return predicateLiteralHasBlank(lit) || p.isLocalOrBuiltInFPred(base.Id.Name)
	case *parserast.PDot:
		return p.shouldRewriteDot(base, lit, importedFPreds)
	default:
		return false
	}
}

func (p predicateConstructorRewriter) shouldRewriteDot(dot *parserast.PDot, lit *parserast.PLiteralValue, importedFPreds map[string]predicateNames) bool {
	qual, ok := dot.Base.(*parserast.PNamedOperand)
	if !ok {
		// Three-or-more-component pred constructors are parsed directly, not as literal candidates.
		util.Violation(fmt.Sprintf("unexpected dotted base in composite-literal/predicate-constructor candidate: %s", dot))
	}
	if imported, ok := importedFPreds[qual.Id.Name]; ok {
		return predicateLiteralHasBlank(lit) || hasPredicateName(imported, dot.Id.Name)
	}
	if predicateLiteralHasBlank(lit) {
		return true
	}
	// A local ADT clause takes precedence over a same-named method predicate.
	return !p.isLocalAdtClause(qual.Id.Name, dot.Id.Name) && p.isLocalOrBuiltInMPred(dot.Id.Name)
}

func hasPredicateName(names predicateNames, name string) bool { _, ok := names[name]; return ok }

func (p predicateConstructorRewriter) isLocalOrBuiltInFPred(name string) bool {
	if hasPredicateName(p.localFPreds, name) {
		return true
	}
	return hasPredicateName(getBuiltInFPredicateNames(), name)
}

func (p predicateConstructorRewriter) isLocalOrBuiltInMPred(name string) bool {
	if hasPredicateName(p.localMPreds, name) {
		return true
	}
	return hasPredicateName(getBuiltInMPredicateNames(), name)
}

func predicateConstructorArgs(lit *parserast.PLiteralValue) parserast.SourcePredArgsVector {
	args := make([]parserast.SourceAstOption[parserast.PExpression], lit.Elems.Len())
	for i, elem := range lit.Elems.Values() {
		exp, ok := elem.Exp.(*parserast.PExpCompositeVal)
		if elem.Key.IsDefined() || !ok {
			util.Violation(fmt.Sprintf("unexpected element form in predicate constructor candidate: %s", elem))
		}
		if _, blank := exp.Exp.(*parserast.PBlankIdentifier); blank {
			args[i] = parserast.NewSourceAstNone[parserast.PExpression]()
		} else {
			args[i] = parserast.NewSourceAstSome(exp.Exp)
		}
	}
	return parserast.NewSourcePredArgsVectorFromMapped(args)
}

func (p predicateConstructorRewriter) buildBase(typ parserast.PLiteralType) parserast.PPredConstructorBase {
	switch n := typ.(type) {
	case *parserast.PNamedOperand:
		return sourcebase.DupPos(p.Positions, n, parserast.Init(&parserast.PFPredBase{Id: n.Id}))
	case *parserast.PDot:
		return sourcebase.DupPos(p.Positions, n, parserast.NewPDottedBase(n))
	default:
		util.Violation(fmt.Sprintf("unexpected base for predicate constructor: %v", typ))
		return nil // Violation always panics.
	}
}

type syntaxAnalyzer struct {
	parser *gobra.GobraParser
	tokens *antlr.CommonTokenStream
	source Source
	errors []*reporting.ParserError
}

func newSyntaxAnalyzer(source Source) *syntaxAnalyzer {
	a := &syntaxAnalyzer{source: source}
	lexer := gobra.NewGobraLexer(antlr.NewInputStream(source.SourceContent()))
	lexer.RemoveErrorListeners()
	lexer.AddErrorListener(NewInformativeErrorListener(&a.errors, source))
	a.tokens = antlr.NewCommonTokenStream(lexer, antlr.TokenDefaultChannel)
	a.parser = gobra.NewGobraParser(a.tokens)
	a.parser.GetInterpreter().SetPredictionMode(antlr.PredictionModeSLL)
	a.parser.RemoveErrorListeners()
	a.parser.SetErrorHandler(NewReportFirstErrorStrategy())
	a.parser.AddErrorListener(NewInformativeErrorListener(&a.errors, source))
	return a
}

func (a *syntaxAnalyzer) parseLL(rule func() antlr.ParserRuleContext, overrideErrors bool) antlr.ParserRuleContext {
	a.tokens.Seek(0)
	a.parser.SetTokenStream(a.tokens)
	a.parser.SetError(nil) // Go's recognizer records errors as well as notifying listeners.
	var llErrors []*reporting.ParserError
	a.parser.RemoveErrorListeners()
	a.parser.AddErrorListener(NewInformativeErrorListener(&llErrors, a.source))
	a.parser.SetErrorHandler(antlr.NewDefaultErrorStrategy())
	a.parser.GetInterpreter().SetPredictionMode(antlr.PredictionModeLL)

	tree, thrown := invokeParser(rule)
	if thrown != nil {
		// Scala parse_LL catches Exception, not Error. Only the concrete
		// native carriers with a known JVM Exception class are handled here.
		// Unclassified Go panics have no established JVM carrier.
		if !parserIsException(thrown.value) {
			panic(thrown.value)
		}
		tree = a.ruleFailure(thrown.value)
	}
	// The lexer still uses the original list. Only the LL parser has this new list.
	if len(llErrors) == 0 {
		a.errors = nil
	} else if overrideErrors {
		a.errors = []*reporting.ParserError{llErrors[0]}
	}
	return tree
}

func (a *syntaxAnalyzer) parse(rule func() antlr.ParserRuleContext) antlr.ParserRuleContext {
	tree, thrown := invokeParser(rule)
	if thrown == nil {
		return tree
	}
	switch thrown.value.(type) {
	case AmbiguityException:
		return a.parseLL(rule, true)
	case ParseCancellationException:
		return a.parseLL(rule, false)
	default:
		return a.ruleFailure(thrown.value)
	}
}

func (a *syntaxAnalyzer) ruleFailure(cause any) antlr.ParserRuleContext {
	message := parserThrowableMessage(cause)
	pos := vpr.SourcePositionObj.Apply((TransformableSource{a.source}).ToPath(), 0, 0)
	a.errors = append(a.errors, reporting.NewParserError(message, pos))
	// As in Scala, an exceptional grammar invocation returns an empty rule context.
	return antlr.NewBaseParserRuleContext(nil, -1)
}

func parseRule[Node any, Rule antlr.ParserRuleContext](source Source, pom *parserast.PositionManager, specOnly bool, rule func(*gobra.GobraParser) Rule) parserResult[Node] {
	a := newSyntaxAnalyzer(source)
	tree := a.parse(func() antlr.ParserRuleContext { return rule(a.parser) })
	if len(a.errors) != 0 {
		return parserLeft[Node](a.errors)
	}
	translator := NewParseTreeTranslator(pom, source, specOnly)
	node, thrown := invokeParser(func() Node { return translator.Translate(tree).(Node) })
	if thrown != nil {
		return parserLeft[Node]([]*reporting.ParserError{translationParserError(source, thrown)})
	}
	if len(translator.Warnings) != 0 {
		warnings := make([]string, len(translator.Warnings))
		for i, warning := range translator.Warnings {
			warnings[i] = fmt.Sprint(warning)
		}
		fmt.Println("Warnings: [" + strings.Join(warnings, "\n") + " ]")
	}
	return parserRight(node)
}

// parserIsException limits the LL catch to known concrete Exception carriers.
// AssertionError, NotImplementedError and unclassified Go panics propagate.
func parserIsException(cause any) bool {
	switch e := cause.(type) {
	case *rt.Throwable:
		// These exact RuntimeException subclasses are emitted by the native
		// source/provider and number-conversion bindings without a distinct
		// Go carrier. Do not infer a class hierarchy from a name suffix.
		if e == nil {
			return false
		}
		switch e.Name {
		case "java.lang.NullPointerException", "java.lang.UnsupportedOperationException",
			"java.lang.NumberFormatException", "java.nio.file.ProviderNotFoundException",
			"java.nio.file.FileSystemNotFoundException", "java.nio.file.ClosedFileSystemException":
			return true
		default:
			return false
		}
	case *rt.Exception, *rt.RuntimeException, *rt.IllegalArgumentException,
		*rt.IllegalStateException, *rt.ClassCastException, *rt.NoSuchElementException,
		*rt.MatchError, *rt.IOException, *rt.FileNotFoundException, *rt.FileSystemAlreadyExistsException,
		*util.LogicException, *util.KnownZ3BugException, *util.UglyErrorMessage, util.AbortedException,
		AmbiguityException, ParseCancellationException, *TranslationFailure, *TranslationWarning,
		*UnsupportedOperatorException, *ptNumberFormatError, *parseTreeMatchError,
		*antlr.BaseRecognitionException, *antlr.FailedPredicateException, *antlr.InputMisMatchException,
		*antlr.NoViableAltException, *antlr.LexerNoViableAltException:
		return true
	default:
		return false
	}
}

type parserRuntimeThrowable interface {
	GetMessage() string
	StackTrace() []string
}

// parserThrowable recognizes the concrete native Throwable carriers; it does
// not call unknown lookalike methods (ANTLR Go has unimplemented getters).
func parserThrowable(cause any) parserRuntimeThrowable {
	switch cause.(type) {
	case *rt.Throwable, *rt.Exception, *rt.RuntimeException, *rt.AssertionError,
		*rt.IllegalArgumentException, *rt.IllegalStateException, *rt.ClassCastException,
		*rt.NoSuchElementException, *rt.NotImplementedError, *rt.MatchError, *rt.IOException,
		*rt.FileNotFoundException, *rt.FileSystemAlreadyExistsException:
		return cause.(parserRuntimeThrowable)
	default:
		return nil
	}
}

// parserThrowableMessage uses the native equivalent of Throwable.getMessage
// for known carriers. Unclassified Go panic values retain their prior rendering.
func parserThrowableMessage(cause any) string {
	if throwable := parserThrowable(cause); throwable != nil {
		return throwable.GetMessage()
	}
	switch cause.(type) {
	case *antlr.BaseRecognitionException, *antlr.FailedPredicateException, *antlr.InputMisMatchException,
		*antlr.NoViableAltException, *antlr.LexerNoViableAltException:
		return cause.(interface{ GetMessage() string }).GetMessage()
	case *TranslationFailure, *TranslationWarning, *UnsupportedOperatorException,
		*util.UglyErrorMessage, *ptNumberFormatError, *parseTreeMatchError:
		return cause.(error).Error()
	default:
		return fmt.Sprint(cause)
	}
}

func translationParserPosition(source Source, coordinates func() (int, int)) *vpr.SourcePosition {
	var path *rt.Path
	switch s := source.(type) {
	case FromFileSource:
		path = s.Path
	case *FromFileSource:
		path = s.Path
	default:
		return nil
	}
	line, column := coordinates()
	return vpr.SourcePositionObj.Apply(path, line, column)
}

func translationParserError(source Source, thrown *parserThrown) *reporting.ParserError {
	switch e := thrown.value.(type) {
	case *TranslationFailure:
		pos := translationParserPosition(source, func() (int, int) {
			return e.Cause.StartPos().Line, e.Cause.EndPos().Column
		})
		message := parserThrowableMessage(e) + " " + thrown.stack[1]
		return reporting.NewParserError(message, pos)
	case *UnsupportedOperatorException:
		pos := translationParserPosition(source, func() (int, int) {
			return e.Cause.StartPos().Line, e.Cause.EndPos().Column
		})
		message := parserThrowableMessage(e) + " " + thrown.stack[0]
		return reporting.NewParserError(message, pos)
	default:
		pos := translationParserPosition(source, func() (int, int) { return 0, 0 })
		message := parserThrowableMessage(thrown.value)
		stack := thrown.stack
		if throwable := parserThrowable(thrown.value); throwable != nil {
			stack = throwable.StackTrace()
		}
		message += " Array(" + strings.Join(stack[:min(4, len(stack))], ", ") + ")"
		return reporting.NewParserError(message, pos)
	}
}

type parserThrown struct {
	value any
	stack []string
}

func invokeParser[T any](fn func() T) (value T, thrown *parserThrown) {
	defer func() {
		if cause := recover(); cause != nil {
			thrown = &parserThrown{value: cause, stack: parserStack()}
		}
	}()
	return fn(), nil
}

func parserStack() []string {
	var pcs [32]uintptr
	frames := runtime.CallersFrames(pcs[:runtime.Callers(3, pcs[:])])
	var stack []string
	for len(stack) < 4 {
		frame, more := frames.Next()
		if frame.Function != "runtime.gopanic" {
			stack = append(stack, fmt.Sprintf("%s(%s:%d)", frame.Function, frame.File, frame.Line))
		}
		if !more {
			break
		}
	}
	return stack
}

// PRewriter combines Kiama's PositionedRewriter and Cloner. The traversals are
// translated in positioned_rewriter.go.
type PRewriter struct{ Positions *sourcebase.Positions }

// DeepClone duplicates all nodes of a term while retaining source positions.
func (r PRewriter) DeepClone(term any) any {
	return positionedDeepClone(r.Positions, term)
}

func (r PRewriter) topDown(term any, attempt func(any) (any, bool)) any {
	return positionedRewriteTopDown(r.Positions, term, attempt)
}

func (r PRewriter) allTopDown(term any, strategy func(any) (any, bool)) any {
	return positionedRewriteAllTopDown(r.Positions, term, strategy)
}
