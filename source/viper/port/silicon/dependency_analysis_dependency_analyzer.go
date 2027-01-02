// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2026 ETH Zurich.

// Source: Silicon src/main/scala/dependencyAnalysis/DependencyAnalyzer.scala

package silicon

import (
	"fmt"
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
	"strconv"
	"strings"
)

// DependencyAnalyzer is the trait of dependency analyzers.
type DependencyAnalyzer interface {
	Is_DependencyAnalyzer()

	// GetMember is `def getMember: ast.Member`.
	GetMember() silver.Member

	// SetAxiomNodes replaces the axiom nodes considered when finalizing the graph.
	// Needed for axioms that are emitted while the member is verified and that the member's graph must take into account.
	SetAxiomNodes(axiomNodes *AxiomNodes)

	AddAssertionNode(node GeneralAssertionNode)
	AddAssumptionNode(node GeneralAssumptionNode)
	AddAssumption(assumption Term, analysisInfos AnalysisInfos, description rt.Option[string]) rt.Option[int]
	// RegisterInhaleChunk is the erased form of the generic Scala member
	// `registerInhaleChunk[CH <: GeneralChunk](buildChunk: Term => CH, perm: Term, labelNode: Option[LabelNode], analysisInfos: AnalysisInfos): CH`.
	// The type parameter is erased to its upper bound GeneralChunk; callers cast with rt.As.
	RegisterInhaleChunk(buildChunk func(Term) GeneralChunk, perm Term, labelNode rt.Option[*LabelNode], analysisInfos AnalysisInfos) GeneralChunk
	// RegisterExhaleChunk is the erased form of the generic Scala member
	// `registerExhaleChunk[CH <: GeneralChunk](buildChunk: Term => CH, perm: Term, labelNodeOpt: Option[LabelNode], analysisInfos: AnalysisInfos): CH`.
	// The type parameter is erased to its upper bound GeneralChunk; callers cast with rt.As.
	RegisterExhaleChunk(buildChunk func(Term) GeneralChunk, perm Term, labelNodeOpt rt.Option[*LabelNode], analysisInfos AnalysisInfos) GeneralChunk

	// CreateLabelNode is `def createLabelNode(label: Var, sourceNodeId: Option[Int]): Option[LabelNode]`.
	CreateLabelNode(label *Var, sourceNodeId rt.Option[int]) rt.Option[*LabelNode]

	CreateAssertOrCheckNode(term Term, analysisInfos AnalysisInfos, isCheck bool) rt.Option[GeneralAssertionNode]
	AddAssertFalseNode(isCheck bool, analysisInfos AnalysisInfos) rt.Option[int]
	AddInfeasibilityNode(isCheck bool, analysisInfos AnalysisInfos) rt.Option[int]
	AddAssertionFailedNode(failedAssertion Term, analysisInfos AnalysisInfos) rt.Option[int]

	// AddDependency adds a dependency between all pairs of source and dest node ids.
	AddDependency(source rt.Option[int], dest rt.Option[int])

	// ProcessUnsatCoreAndAddDependencies adds all components of the UNSAT core as dependencies of the provided assertion.
	//
	// @param unsatCore The labels in the UNSAT core as reported by Z3.
	// @param assertionId the id of the assertion that was proven using the UNSAT core
	ProcessUnsatCoreAndAddDependencies(unsatCore []string, assertionId int)

	// AddDependenciesForAbstractMembers adds dependencies between all pairs of sourceExps and targetExps, where sourceExps should be preconditions and
	// targetExps should be postconditions of an abstract function or method.
	AddDependenciesForAbstractMembers(sourceExps []silver.Exp, targetExps []silver.Exp, analysisInfos AnalysisInfos)

	// AddAssertionWithDepToInfeasNode adds an assertion and assumption node with the given analysis source info including dependencies to the current infeasibility node.
	AddAssertionWithDepToInfeasNode(infeasNodeId rt.Option[int], analysisInfos AnalysisInfos)

	// BuildFinalGraph returns the final dependency graph representing all (direct and transitive) intraprocedural dependencies.
	BuildFinalGraph() rt.Option[*DependencyGraph[*IntraProcedural]]

	// AddCustomDependenciesBetweenMergeInfos stores the information that all nodes having a merge info in sourceExps should be connected to all nodes having a
	// merge info in targetExps.
	// These edges are eventually added when building the final graph ([[viper.silicon.dependencyAnalysis.DependencyAnalyzer#buildFinalGraph]]).
	AddCustomDependenciesBetweenMergeInfos(sourceExps []silver.Exp, targetExps []silver.Exp)
}

// DependencyAnalyzerBase is the trait `DependencyAnalyzer` behaviour shared by its implementations:
// `DependencyAnalyzer` in Scala declares the abstract members plus the concrete `protected val dependencyGraph`,
// the default methods `registerInhaleChunk`/`registerExhaleChunk` and the default no-op `addAssertionWithDepToInfeasNode`.
// Go interfaces cannot carry state, so the concrete members are provided by DependencyAnalyzerBase which every
// implementation embeds.
type DependencyAnalyzerBase struct {
	rt.SelfHolder
	dependencyGraph *DependencyGraph[*Init]
}

// InitDependencyAnalyzerBase initialises the trait state (`protected val dependencyGraph: DependencyGraph[Init] = new DependencyGraph()`).
func (b *DependencyAnalyzerBase) InitDependencyAnalyzerBase() {
	b.dependencyGraph = NewDependencyGraph[*Init]()
}

// DependencyGraph is the protected val `dependencyGraph: DependencyGraph[Init]`.
func (b *DependencyAnalyzerBase) DependencyGraph() *DependencyGraph[*Init] {
	return b.dependencyGraph
}

// RegisterInhaleChunk is the default body `= buildChunk(perm)` of the trait method.
func (b *DependencyAnalyzerBase) RegisterInhaleChunk(buildChunk func(Term) GeneralChunk, perm Term, labelNode rt.Option[*LabelNode], analysisInfos AnalysisInfos) GeneralChunk {
	return buildChunk(perm)
}

// RegisterExhaleChunk is the default body `= buildChunk(perm)` of the trait method.
func (b *DependencyAnalyzerBase) RegisterExhaleChunk(buildChunk func(Term) GeneralChunk, perm Term, labelNodeOpt rt.Option[*LabelNode], analysisInfos AnalysisInfos) GeneralChunk {
	return buildChunk(perm)
}

// AddAssertionWithDepToInfeasNode is the default body `= {}` of the trait method.
func (b *DependencyAnalyzerBase) AddAssertionWithDepToInfeasNode(infeasNodeId rt.Option[int], analysisInfos AnalysisInfos) {
}

// DependencyAnalyzerObjT is the object DependencyAnalyzer.
type DependencyAnalyzerObjT struct {
	// analysisLabelName is the `val analysisLabelName: String = "$$analysisLabel$$"`.
	analysisLabelName string
	// assumptionLabelPrefix etc. are the private vals of the object.
	assumptionLabelPrefix string
	assertionLabelPrefix  string
	axiomLabelPrefix      string
	labelPrefixes_        rt.Lazy[[]string]
}

// DependencyAnalyzerObj is the singleton of the object DependencyAnalyzer.
var DependencyAnalyzerObj = newDependencyAnalyzerObjT()

func newDependencyAnalyzerObjT() *DependencyAnalyzerObjT {
	x := &DependencyAnalyzerObjT{}
	x.analysisLabelName = "$$analysisLabel$$"
	x.assumptionLabelPrefix = "assumption"
	x.assertionLabelPrefix = "assertion"
	x.axiomLabelPrefix = "axiom"
	return x
}

// AnalysisLabelName is the val `analysisLabelName`.
func (o *DependencyAnalyzerObjT) AnalysisLabelName() string { return o.analysisLabelName }

// labelPrefixes is the private lazy val `labelPrefixes = Seq(assumptionLabelPrefix, assertionLabelPrefix, axiomLabelPrefix)`.
func (o *DependencyAnalyzerObjT) labelPrefixes() []string {
	return o.labelPrefixes_.Get(func() []string {
		return []string{o.assumptionLabelPrefix, o.assertionLabelPrefix, o.axiomLabelPrefix}
	})
}

// extractAnnotationFromInfo is `private def extractAnnotationFromInfo(info: ast.Info, annotationKey: String): Option[Seq[String]]`.
func (*DependencyAnalyzerObjT) extractAnnotationFromInfo(info silver.Info, annotationKey string) rt.Option[[]string] {
	for _, ai := range silver.Info_GetAllInfos[*silver.AnnotationInfo](info) {
		if ai.Values().Contains(annotationKey) {
			return ai.Values().Get(annotationKey)
		}
	}
	return rt.None[[]string]()
}

// CheckedInfos is `def checkedInfos(analysisInfos: AnalysisInfos, memberName: String, options: DependencyAnalysisOptions): AnalysisInfos`.
//
// Every node is built from infos that passed through here, so that incomplete infos are reported.
func (o *DependencyAnalyzerObjT) CheckedInfos(analysisInfos AnalysisInfos, memberName string, options *DependencyAnalysisOptions) AnalysisInfos {
	missingInfos := analysisInfos.MissingInfos()
	if len(missingInfos) > 0 {
		message := fmt.Sprintf("Dependency analysis results might be unsound because of incomplete infos in member %s: %s",
			memberName, strings.Join(missingInfos, "; "))
		if options.EnableDebugging() {
			panic(rt.NewRuntimeException(message))
		}
		o.logger().Warn(message)
	}
	return analysisInfos
}

// logger returns the logger of the LazyLogging mixin, cached.
func (o *DependencyAnalyzerObjT) logger() *logging.Logger {
	return logging.GetLogger("viper.silicon.dependencyAnalysis.DependencyAnalyzer$")
}

// ExtractEnableAnalysisFromInfo is `def extractEnableAnalysisFromInfo(info: ast.Info): Option[Boolean]`.
func (o *DependencyAnalyzerObjT) ExtractEnableAnalysisFromInfo(info silver.Info) rt.Option[bool] {
    if silver.HasScopedSourceAnnotationRoot(info){
        return sourceAnnotationEnableAnalysis(info,silver.DependencyAnalysisAnnotations.EnableDependencyAnalysisKey())
    }
	annotation := o.extractAnnotationFromInfo(info, silver.DependencyAnalysisAnnotations.EnableDependencyAnalysisKey())
	if annotation.IsDefined() && len(annotation.Get()) > 0 {
		if b, ok := parseBooleanOption(annotation.Get()[0]); ok {
			return rt.Some(b)
		}
	}
	return rt.None[bool]()
}

// parseBooleanOption mirrors Scala's String.toBooleanOption, which only accepts "true" and "false" case-insensitively.
func parseBooleanOption(s string) (b bool, ok bool) {
	if strings.EqualFold(s, "true") {
		return true, true
	}
	if strings.EqualFold(s, "false") {
		return false, true
	}
	return false, false
}

// CreateAssumptionLabel is `def createAssumptionLabel(id: Option[Int]): Option[String]`.
func (o *DependencyAnalyzerObjT) CreateAssumptionLabel(id rt.Option[int]) rt.Option[string] {
	return o.createLabel(o.assumptionLabelPrefix, id)
}

// CreateAssertionLabel is `def createAssertionLabel(id: Option[Int]): Option[String]`.
func (o *DependencyAnalyzerObjT) CreateAssertionLabel(id rt.Option[int]) rt.Option[string] {
	return o.createLabel(o.assertionLabelPrefix, id)
}

// CreateAxiomLabel is `def createAxiomLabel(id: Option[Int]): Option[String]`.
func (o *DependencyAnalyzerObjT) CreateAxiomLabel(id rt.Option[int]) rt.Option[string] {
	return o.createLabel(o.axiomLabelPrefix, id)
}

// createLabel is `private def createLabel(description: String, id: Option[Int]): Option[String] = id.map(description + "_" + _)`.
func (o *DependencyAnalyzerObjT) createLabel(description string, id rt.Option[int]) rt.Option[string] {
	return id.Map(func(i int) string { return description + "_" + rt.Str(i) })
}

// IsAnalysisLabel is `def isAnalysisLabel(v: Var): Boolean = v.id.name.startsWith(analysisLabelName)`.
func (o *DependencyAnalyzerObjT) IsAnalysisLabel(v *Var) bool {
	return strings.HasPrefix(v.Id().Name(), o.analysisLabelName)
}

// GetIdFromLabel is `def getIdFromLabel(label: String): Option[Int]`.
func (o *DependencyAnalyzerObjT) GetIdFromLabel(label string) rt.Option[int] {
	parts := rt.JavaSplit(label, "_")
	if rt.Exists(o.labelPrefixes(), func(p string) bool { return strings.HasPrefix(parts[0], p) }) {
		if i, ok := parseStringToIntOption(parts[1]); ok {
			return rt.Some(i)
		}
		return rt.None[int]()
	}
	return rt.None[int]()
}

// parseStringToIntOption mirrors Scala's String.toIntOption, which is None outside the 32-bit range.
func parseStringToIntOption(s string) (int, bool) {
	i, err := strconv.ParseInt(s, 10, 32)
	if err != nil {
		return 0, false
	}
	return int(i), true
}

// DefaultDependencyAnalyzer is the class
//
//	DefaultDependencyAnalyzer(member: ast.Member, options: DependencyAnalysisOptions, private var axiomNodes: AxiomNodes)
//	  extends DependencyAnalyzer
type DefaultDependencyAnalyzer struct {
	DependencyAnalyzerBase
	member     silver.Member
	options    *DependencyAnalysisOptions
	axiomNodes *AxiomNodes

	// customMergeDependencies is `protected var customMergeDependencies: Set[(Set[DependencyAnalysisMergeInfo], Set[DependencyAnalysisMergeInfo])] = Set.empty`.
	customMergeDependencies rt.Set[rt.Tuple2[rt.Set[silver.DependencyAnalysisMergeInfo], rt.Set[silver.DependencyAnalysisMergeInfo]]]
}

// NewDefaultDependencyAnalyzer is the constructor of DefaultDependencyAnalyzer.
func NewDefaultDependencyAnalyzer(member silver.Member, options *DependencyAnalysisOptions, axiomNodes *AxiomNodes) *DefaultDependencyAnalyzer {
	x := &DefaultDependencyAnalyzer{member: member, options: options, axiomNodes: axiomNodes}
	x.InitSelf(x)
	x.InitDependencyAnalyzerBase()
	x.customMergeDependencies = rt.EmptySet[rt.Tuple2[rt.Set[silver.DependencyAnalysisMergeInfo], rt.Set[silver.DependencyAnalysisMergeInfo]]]()
	return x
}

func (*DefaultDependencyAnalyzer) Is_DependencyAnalyzer() {}

// AxiomNodes is the private var `axiomNodes: AxiomNodes`.
func (x *DefaultDependencyAnalyzer) AxiomNodes() *AxiomNodes { return x.axiomNodes }

// CustomMergeDependencies is the protected var `customMergeDependencies`.
func (x *DefaultDependencyAnalyzer) CustomMergeDependencies() rt.Set[rt.Tuple2[rt.Set[silver.DependencyAnalysisMergeInfo], rt.Set[silver.DependencyAnalysisMergeInfo]]] {
	return x.customMergeDependencies
}

// SetCustomMergeDependencies sets the var `customMergeDependencies`.
func (x *DefaultDependencyAnalyzer) SetCustomMergeDependencies(v rt.Set[rt.Tuple2[rt.Set[silver.DependencyAnalysisMergeInfo], rt.Set[silver.DependencyAnalysisMergeInfo]]]) {
	x.customMergeDependencies = v
}

// GetMember is `override def getMember: ast.Member = member`.
func (x *DefaultDependencyAnalyzer) GetMember() silver.Member { return x.member }

// checked is `private def checked(analysisInfos: AnalysisInfos): AnalysisInfos = DependencyAnalyzer.checkedInfos(analysisInfos, member.name, options)`.
func (x *DefaultDependencyAnalyzer) checked(analysisInfos AnalysisInfos) AnalysisInfos {
	return DependencyAnalyzerObj.CheckedInfos(analysisInfos, x.member.Name(), x.options)
}

// assumptionMetadata is `private def assumptionMetadata(analysisInfos: AnalysisInfos): NodeMetadata = NodeMetadata.forAssumption(checked(analysisInfos), getMember.name)`.
func (x *DefaultDependencyAnalyzer) assumptionMetadata(analysisInfos AnalysisInfos) *NodeMetadata {
	return NodeMetadataObj.ForAssumption(x.checked(analysisInfos), x.GetMember().Name())
}

// assertionMetadata is `private def assertionMetadata(analysisInfos: AnalysisInfos): NodeMetadata = NodeMetadata.forAssertion(checked(analysisInfos), getMember.name)`.
func (x *DefaultDependencyAnalyzer) assertionMetadata(analysisInfos AnalysisInfos) *NodeMetadata {
	return NodeMetadataObj.ForAssertion(x.checked(analysisInfos), x.GetMember().Name())
}

// SetAxiomNodes is `override def setAxiomNodes(axiomNodes: AxiomNodes): Unit = { this.axiomNodes = axiomNodes }`.
func (x *DefaultDependencyAnalyzer) SetAxiomNodes(axiomNodes *AxiomNodes) {
	x.axiomNodes = axiomNodes
}

// AddAssumptionNode is `override def addAssumptionNode(node: GeneralAssumptionNode): Unit = dependencyGraph.addAssumptionNode(node)`.
func (x *DefaultDependencyAnalyzer) AddAssumptionNode(node GeneralAssumptionNode) {
	x.DependencyGraph().AddAssumptionNode(node)
}

// AddAssertionNode is `override def addAssertionNode(node: GeneralAssertionNode): Unit = dependencyGraph.addAssertionNode(node)`.
func (x *DefaultDependencyAnalyzer) AddAssertionNode(node GeneralAssertionNode) {
	x.DependencyGraph().AddAssertionNode(node)
}

// AddAssumption is `override def addAssumption(assumption: Term, analysisInfos: AnalysisInfos, description: Option[String]): Option[Int]`.
func (x *DefaultDependencyAnalyzer) AddAssumption(assumption Term, analysisInfos AnalysisInfos, description rt.Option[string]) rt.Option[int] {
	node := DependencyNodeFactory.CreateSimpleAssumptionNode(assumption, description, x.assumptionMetadata(analysisInfos))
	x.AddAssumptionNode(node)
	return rt.Some(node.Id())
}

// RegisterExhaleChunk is `override def registerExhaleChunk[CH <: GeneralChunk](buildChunk: Term => CH, perm: Term, labelNodeOpt: Option[LabelNode], analysisInfos: AnalysisInfos): CH`.
func (x *DefaultDependencyAnalyzer) RegisterExhaleChunk(buildChunk func(Term) GeneralChunk, perm Term, labelNodeOpt rt.Option[*LabelNode], analysisInfos AnalysisInfos) GeneralChunk {
	labelNode := labelNodeOpt.Get()
	chunk := buildChunk(IteObj.Apply(rt.T3[Term, Term, Term](labelNode.Term(), perm, NoPerm)))
	chunkNode := x.addPermissionExhaleNode(chunk, chunk.Perm(), analysisInfos, labelNode)
	if chunkNode.IsDefined() {
		x.AddDependency(chunkNode, rt.Some(labelNode.Id()))
	}
	return chunk
}

// RegisterInhaleChunk is `override def registerInhaleChunk[CH <: GeneralChunk](buildChunk: Term => CH, perm: Term, labelNodeOpt: Option[LabelNode], analysisInfos: AnalysisInfos): CH`.
func (x *DefaultDependencyAnalyzer) RegisterInhaleChunk(buildChunk func(Term) GeneralChunk, perm Term, labelNodeOpt rt.Option[*LabelNode], analysisInfos AnalysisInfos) GeneralChunk {
	labelNode := labelNodeOpt.Get()
	chunk := buildChunk(IteObj.Apply(rt.T3[Term, Term, Term](labelNode.Term(), perm, NoPerm)))
	chunkNode := x.addPermissionInhaleNode(chunk, chunk.Perm(), analysisInfos, labelNode)
	if chunkNode.IsDefined() {
		x.AddDependency(chunkNode, rt.Some(labelNode.Id()))
	}
	return chunk
}

// addPermissionInhaleNode is `private def addPermissionInhaleNode(chunk: Chunk, permAmount: Term, analysisInfos: AnalysisInfos, labelNode: LabelNode): Option[Int]`.
func (x *DefaultDependencyAnalyzer) addPermissionInhaleNode(chunk Chunk, permAmount Term, analysisInfos AnalysisInfos, labelNode *LabelNode) rt.Option[int] {
	node := DependencyNodeFactory.CreatePermissionInhaleNode(chunk, permAmount, x.assumptionMetadata(analysisInfos), labelNode)
	x.AddAssumptionNode(node)
	return rt.Some(node.Id())
}

// addPermissionExhaleNode is `private def addPermissionExhaleNode(chunk: Chunk, permAmount: Term, analysisInfos: AnalysisInfos, labelNode: LabelNode): Option[Int]`.
func (x *DefaultDependencyAnalyzer) addPermissionExhaleNode(chunk Chunk, permAmount Term, analysisInfos AnalysisInfos, labelNode *LabelNode) rt.Option[int] {
	node := DependencyNodeFactory.CreatePermissionExhaleNode(chunk, permAmount, x.assertionMetadata(analysisInfos), labelNode, false)
	x.AddAssertionNode(node)
	return rt.Some(node.Id())
}

// CreateLabelNode is `override def createLabelNode(label: Var, sourceNodeId: Option[Int]): Option[LabelNode]`.
func (x *DefaultDependencyAnalyzer) CreateLabelNode(label *Var, sourceNodeId rt.Option[int]) rt.Option[*LabelNode] {
	labelNode := DependencyNodeFactory.CreateLabelNode(label, x.GetMember().Name())
	x.AddAssumptionNode(labelNode)
	x.DependencyGraph().AddEdges2(rt.SetOf(sourceNodeId.ToSeq()...), labelNode.Id())
	return rt.Some(labelNode)
}

// CreateAssertOrCheckNode is `override def createAssertOrCheckNode(term: Term, analysisInfos: AnalysisInfos, isCheck: Boolean): Option[GeneralAssertionNode]`.
func (x *DefaultDependencyAnalyzer) CreateAssertOrCheckNode(term Term, analysisInfos AnalysisInfos, isCheck bool) rt.Option[GeneralAssertionNode] {
	metadata := x.assertionMetadata(analysisInfos)
	if isCheck {
		return rt.Some[GeneralAssertionNode](DependencyNodeFactory.CreateSimpleCheckNode(term, metadata, false))
	}
	return rt.Some[GeneralAssertionNode](DependencyNodeFactory.CreateSimpleAssertionNode(term, metadata, false))
}

// addAssertNode is `private def addAssertNode(term: Term, analysisInfos: AnalysisInfos): Option[Int]`.
func (x *DefaultDependencyAnalyzer) addAssertNode(term Term, analysisInfos AnalysisInfos) rt.Option[int] {
	node := x.CreateAssertOrCheckNode(term, analysisInfos, false)
	if node.IsDefined() {
		x.AddAssertionNode(node.Get())
	}
	return node.Map(func(n GeneralAssertionNode) int { return n.Id() })
}

// AddAssertFalseNode is `override def addAssertFalseNode(isCheck: Boolean, analysisInfos: AnalysisInfos): Option[Int]`.
func (x *DefaultDependencyAnalyzer) AddAssertFalseNode(isCheck bool, analysisInfos AnalysisInfos) rt.Option[int] {
	node := x.CreateAssertOrCheckNode(FalseObj, analysisInfos, isCheck)
	x.AddAssertionNode(node.Get())
	return node.Map(func(n GeneralAssertionNode) int { return n.Id() })
}

// AddInfeasibilityNode is `override def addInfeasibilityNode(isCheck: Boolean, analysisInfos: AnalysisInfos): Option[Int]`.
func (x *DefaultDependencyAnalyzer) AddInfeasibilityNode(isCheck bool, analysisInfos AnalysisInfos) rt.Option[int] {
	x.checked(analysisInfos)
	node := DependencyNodeFactory.CreateInfeasibilityNode(analysisInfos.GetSourceInfo(),
		analysisInfos.GetDependencyType().AssumptionType(), x.GetMember().Name())
	x.AddAssumptionNode(node)
	return rt.Some(node.Id())
}

// AddAssertionFailedNode is `override def addAssertionFailedNode(failedAssertion: Term, analysisInfos: AnalysisInfos): Option[Int]`.
func (x *DefaultDependencyAnalyzer) AddAssertionFailedNode(failedAssertion Term, analysisInfos AnalysisInfos) rt.Option[int] {
	baseMetadata := x.assumptionMetadata(analysisInfos)
	assumeNode := DependencyNodeFactory.CreateSimpleAssumptionNode(failedAssertion, rt.None[string](),
		NewNodeMetadata(baseMetadata.SourceInfo(), analysisInfos.GetDependencyType().AssertionType(), baseMetadata.MergeInfo(), baseMetadata.JoinInfos(), baseMetadata.MemberStr()))
	assertFailedNode := DependencyNodeFactory.CreateSimpleAssertionNode(failedAssertion, x.assertionMetadata(analysisInfos), true)
	x.DependencyGraph().AddNode(assumeNode)
	x.DependencyGraph().AddNode(assertFailedNode)
	x.DependencyGraph().AddEdges2(rt.SetOf(assumeNode.Id()), assertFailedNode.Id())
	return rt.Some(assertFailedNode.Id())
}

// AddDependency is `override def addDependency(source: Option[Int], dest: Option[Int]): Unit`.
func (x *DefaultDependencyAnalyzer) AddDependency(source rt.Option[int], dest rt.Option[int]) {
	if source.IsDefined() && dest.IsDefined() {
		x.DependencyGraph().AddEdges(source.Get(), rt.SetOf(dest.Get()))
	}
}

// ProcessUnsatCoreAndAddDependencies is `override def processUnsatCoreAndAddDependencies(unsatCore: Seq[String], assertionId: Int): Unit`.
func (x *DefaultDependencyAnalyzer) ProcessUnsatCoreAndAddDependencies(unsatCore []string, assertionId int) {
	assumptionIds := rt.SetOf(rt.FlatMap(unsatCore, func(l string) []int {
		if i, ok := DependencyAnalyzerObj.GetIdFromLabel(l).Unpack(); ok {
			return []int{i}
		}
		return nil
	})...)
	// TODO ake: collect vacuous proof information
	// if (!assumptionIds.contains(assertionId))
	//   dependencyGraph.addVacuousProof(assertionId)
	x.DependencyGraph().AddEdges2(assumptionIds.Diff(rt.SetOf(assertionId)), assertionId)
}

// AddDependenciesForAbstractMembers is `override def addDependenciesForAbstractMembers(sourceExps: Seq[ast.Exp], targetExps: Seq[ast.Exp], analysisInfos: AnalysisInfos): Unit`.
func (x *DefaultDependencyAnalyzer) AddDependenciesForAbstractMembers(sourceExps []silver.Exp, targetExps []silver.Exp, analysisInfos AnalysisInfos) {
	sourceNodeIds := rt.FlatMap(sourceExps, func(e silver.Exp) []int {
		infos := analysisInfos.AddInfo(e.Info(), e).WithJoinInfo(silver.NewEvalStackDependencyAnalysisJoin(silver.JoinType.Sink(), silver.EdgeType.Up()))
		if r, ok := x.AddAssumption(TrueObj, infos, rt.None[string]()).Unpack(); ok {
			return []int{r}
		}
		return nil
	})
	targetNodes := rt.FlatMap(targetExps, func(e silver.Exp) []int {
		infos := analysisInfos.AddInfo(e.Info(), e).WithJoinInfo(silver.NewEvalStackDependencyAnalysisJoin(silver.JoinType.Source(), silver.EdgeType.Down()))
		if r, ok := x.addAssertNode(TrueObj, infos).Unpack(); ok {
			return []int{r}
		}
		return nil
	})
	x.DependencyGraph().AddEdges3(rt.SetOf(sourceNodeIds...), rt.SetOf(targetNodes...))
}

// AddCustomDependenciesBetweenMergeInfos is `override def addCustomDependenciesBetweenMergeInfos(sourceExps: Seq[Exp], targetExps: Seq[Exp]): Unit`.
func (x *DefaultDependencyAnalyzer) AddCustomDependenciesBetweenMergeInfos(sourceExps []silver.Exp, targetExps []silver.Exp) {
	sourceMergeInfos := rt.SetOf(rt.FlatMap(sourceExps, func(e silver.Exp) []silver.DependencyAnalysisMergeInfo {
		mi := silver.Info_GetUniqueInfo[silver.DependencyAnalysisMergeInfo](e.Info())
		if mi.IsDefined() && mi.Get().IsMerge() {
			return []silver.DependencyAnalysisMergeInfo{mi.Get()}
		}
		return nil
	})...)
	targetMergeInfos := rt.SetOf(rt.FlatMap(targetExps, func(e silver.Exp) []silver.DependencyAnalysisMergeInfo {
		mi := silver.Info_GetUniqueInfo[silver.DependencyAnalysisMergeInfo](e.Info())
		if mi.IsDefined() && mi.Get().IsMerge() {
			return []silver.DependencyAnalysisMergeInfo{mi.Get()}
		}
		return nil
	})...)

	x.SetCustomMergeDependencies(rt.SetOf(rt.T2(sourceMergeInfos, targetMergeInfos)).Union(x.CustomMergeDependencies()))
}

// AddCustomMergeDependencies is `protected def addCustomMergeDependencies(mergedGraph: DependencyGraph[IntraProcedural]): Unit`.
func (x *DefaultDependencyAnalyzer) AddCustomMergeDependencies(mergedGraph *DependencyGraph[*IntraProcedural]) {
	nodeIdsWithMergeInfos := func(mergeInfos rt.Set[silver.DependencyAnalysisMergeInfo]) rt.Set[int] {
		return rt.SetOf(rt.Concat(
			rt.Map1(rt.Filter(mergedGraph.GetNodes().ToSeq(), func(node DependencyAnalysisNode) bool {
				return mergeInfos.Contains(node.MergeInfo())
			}), func(node DependencyAnalysisNode) int { return node.Id() }),
			rt.FlatMap(mergeInfos.ToSeq(), func(mi silver.DependencyAnalysisMergeInfo) []int {
				return x.axiomNodes.IdsWithMergeInfo(mi).ToSeq()
			}),
		)...)
	}

	for _, dep := range x.CustomMergeDependencies().ToSeq() {
		mergedGraph.AddEdges3(nodeIdsWithMergeInfos(dep.F1), nodeIdsWithMergeInfos(dep.F2))
	}
}

// BuildFinalGraph is `override def buildFinalGraph(): Option[DependencyGraph[IntraProcedural]]`.
//
// @return the final dependency graph
// This operation ensures sound computation of transitive dependencies by adding edges between nodes originating from the same
// source code statement.
// Further, this operation removes unnecessary details from the graph by, for example, removing label nodes and merging identical nodes.
func (x *DefaultDependencyAnalyzer) BuildFinalGraph() rt.Option[*DependencyGraph[*IntraProcedural]] {
	x.DependencyGraph().RemoveLabelNodes()
	var mergedGraph *DependencyGraph[*IntraProcedural]
	if x.options.EnableDebugging() {
		mergedGraph = x.asIntraProceduralGraph()
	} else {
		mergedGraph = x.buildAndGetMergedGraph()
	}
	x.addTransitiveEdges(mergedGraph)
	if !x.options.EnableDebugging() {
		mergedGraph.RemoveInternalNodes(x.axiomNodes.IsRemovableInternalNode)
	}
	return rt.Some(mergedGraph)
}

// asIntraProceduralGraph writes out the Scala `dependencyGraph.asInstanceOf[DependencyGraph[IntraProcedural]]`:
// the graph state type parameter of DependencyGraph is a phantom type in Go (it only appears in the
// `DependencyGraphState` constraint), so the underlying graph is shared and the view has the requested state type.
func (x *DefaultDependencyAnalyzer) asIntraProceduralGraph() *DependencyGraph[*IntraProcedural] {
	return dependencyGraphAsIntraprocedural(x.DependencyGraph())
}

// dependencyGraphAsIntraprocedural reinterprets a *DependencyGraph[*Init] as *DependencyGraph[*IntraProcedural].
// The state parameter is only carried by the pointer type; the fields and methods are identical.
func dependencyGraphAsIntraprocedural(g *DependencyGraph[*Init]) *DependencyGraph[*IntraProcedural] {
	return &DependencyGraph[*IntraProcedural]{
		intraMethodEdges:                g.intraMethodEdges,
		edgesConnectingMethodsDownwards: g.edgesConnectingMethodsDownwards,
		edgesConnectingMethodsUpwards:   g.edgesConnectingMethodsUpwards,
		allEdges:                        g.allEdges,
		assumptionNodes:                 g.assumptionNodes,
		assertionNodes:                  g.assertionNodes,
	}
}

// addTransitiveEdges is `private def addTransitiveEdges(mergedGraph: DependencyGraph[IntraProcedural]): Unit`.
//
// Adds edges between the nodes with identical merge info and the ones to be connected as given by the custom merge dependencies
// to the merged graph. This step is necessary to ensure that the low-level graph is connected and encodes all direct
// and indirect dependencies.
func (x *DefaultDependencyAnalyzer) addTransitiveEdges(mergedGraph *DependencyGraph[*IntraProcedural]) {
	nodesPerSourceInfo := rt.GroupBy(
		rt.Filter(mergedGraph.GetNodes().ToSeq(), func(n DependencyAnalysisNode) bool { return n.MergeInfo().IsMerge() }),
		func(n DependencyAnalysisNode) silver.DependencyAnalysisMergeInfo { return n.MergeInfo() })
	for _, e := range nodesPerSourceInfo.Entries() {
		mergeInfo, nodes := e.F1, e.F2
		axiomIds := x.axiomNodes.IdsWithMergeInfo(mergeInfo)
		var asserts []int
		for _, n := range nodes {
			if _, ok := n.(GeneralAssertionNode); ok {
				asserts = append(asserts, n.Id())
			}
		}
		var assumes []int
		for _, n := range nodes {
			if _, isLabel := n.(*LabelNode); isLabel {
				continue
			}
			if _, ok := n.(GeneralAssumptionNode); ok {
				assumes = append(assumes, n.Id())
			}
		}
		mergedGraph.AddEdges3(rt.SetOf(asserts...), rt.SetOf(rt.Concat(assumes, axiomIds.ToSeq())...))
		var checks []int
		for _, n := range nodes {
			if _, ok := n.(*SimpleCheckNode); ok {
				checks = append(checks, n.Id())
			}
		}
		var notChecks []int
		for _, n := range nodes {
			if _, isCheck := n.(*SimpleCheckNode); !isCheck {
				notChecks = append(notChecks, n.Id())
			}
		}
		mergedGraph.AddEdges3(rt.SetOf(checks...), rt.SetOf(rt.Concat(notChecks, axiomIds.ToSeq())...)) // TODO ake: why do we need this?
	}

	x.AddCustomMergeDependencies(mergedGraph)
}

// buildAndGetMergedGraph is `private def buildAndGetMergedGraph(): DependencyGraph[IntraProcedural]`.
//
// Creates a new graph where nodes that only differ in irrelevant information are merged into one node.
// As a result, this operation removes some lower-level details from the graph.
// This step can be skipped for debugging purposes by setting the enableDependencyAnalysisDebugging flag. Doing so
// has no effect on the dependency results but allows to inspect low-level details while debugging and exporting
// the low-level graph containing all details.
func (x *DefaultDependencyAnalyzer) buildAndGetMergedGraph() *DependencyGraph[*IntraProcedural] {
	keepNode := func(n DependencyAnalysisNode) bool {
		switch n.(type) {
		case *InfeasibilityNode, *AxiomAssumptionNode:
			return true
		default:
			return !n.MergeInfo().IsMerge() || len(n.JoinInfos()) > 0
		}
	}

	mergedGraph := NewDependencyGraph[*IntraProcedural]()
	nodeMap := rt.NewMutMap[int, int]()

	for _, n := range rt.Filter(x.DependencyGraph().GetAssumptionNodes().ToSeq(), func(n GeneralAssumptionNode) bool { return keepNode(n) }) {
		nodeMap.Put(n.Id(), n.Id())
		mergedGraph.AddAssumptionNode(n)
	}
	assumptionNodesBySource := rt.GroupBy(
		rt.Filter(x.DependencyGraph().GetAssumptionNodes().ToSeq(), func(n GeneralAssumptionNode) bool { return !keepNode(n) }),
		func(n GeneralAssumptionNode) *NodeMetadata { return n.Metadata() })
	for _, e := range assumptionNodesBySource.Entries() {
		metadata, assumptionNodes := e.F1, e.F2
		if len(assumptionNodes) > 0 {
			newNode := DependencyNodeFactory.CreateSimpleAssumptionNode(TrueObj, rt.None[string](), metadata)
			for _, n := range assumptionNodes {
				nodeMap.Put(n.Id(), newNode.Id())
			}
			mergedGraph.AddAssumptionNode(newNode)
		}
	}

	for _, n := range rt.Filter(x.DependencyGraph().GetAssertionNodes().ToSeq(), func(n GeneralAssertionNode) bool { return keepNode(n) }) {
		nodeMap.Put(n.Id(), n.Id())
		mergedGraph.AddAssertionNode(n)
	}
	assertionNodesBySource := rt.GroupBy(
		rt.Filter(x.DependencyGraph().GetAssertionNodes().ToSeq(), func(n GeneralAssertionNode) bool { return !keepNode(n) }),
		func(n GeneralAssertionNode) *NodeMetadata { return n.Metadata() })
	for _, e := range assertionNodesBySource.Entries() {
		metadata, assertionNodes := e.F1, e.F2
		if len(assertionNodes) > 0 {
			newNode := DependencyNodeFactory.CreateSimpleAssertionNode(TrueObj, metadata, rt.Exists(assertionNodes, func(n GeneralAssertionNode) bool {
				return n.HasFailed()
			}))
			for _, n := range assertionNodes {
				nodeMap.Put(n.Id(), newNode.Id())
			}
			mergedGraph.AddAssertionNode(newNode)
		}
	}

	for _, e := range x.DependencyGraph().GetAllEdges().Entries() {
		target, deps := e.F1, e.F2
		newTarget := nodeMap.GetOrElse(target, func() int { return target })
		mergedGraph.AddEdges2(deps.Map(func(d int) int {
			return nodeMap.GetOrElse(d, func() int { return d })
		}), newTarget)
	}

	return mergedGraph
}

// AddAssertionWithDepToInfeasNode is `override def addAssertionWithDepToInfeasNode(infeasNodeId: Option[Int], analysisInfos: AnalysisInfos): Unit`.
//
// Adds an assertion node with the given analysis source info and dependencies to the current infeasibility node.
// The resulting assertion node is required to detect dependencies of the source statement/expression on infeasible paths.
func (x *DefaultDependencyAnalyzer) AddAssertionWithDepToInfeasNode(infeasNodeId rt.Option[int], analysisInfos AnalysisInfos) {
	newAssertionNodeId := x.addAssertNode(FalseObj, analysisInfos)
	x.AddDependency(infeasNodeId, newAssertionNodeId)
}

// NoDependencyAnalyzer is the class NoDependencyAnalyzer, which is used by default and does nothing.
type NoDependencyAnalyzer struct {
	DependencyAnalyzerBase
}

// NewNoDependencyAnalyzer is the constructor of NoDependencyAnalyzer.
func NewNoDependencyAnalyzer() *NoDependencyAnalyzer {
	x := &NoDependencyAnalyzer{}
	x.InitSelf(x)
	x.InitDependencyAnalyzerBase()
	return x
}

func (*NoDependencyAnalyzer) Is_DependencyAnalyzer() {}

// GetMember is `override def getMember: ast.Member = ast.Method("none", Seq.empty, Seq.empty, Seq.empty, Seq.empty, None)()`.
func (*NoDependencyAnalyzer) GetMember() silver.Member {
	return silver.NewMethod("none", []*silver.LocalVarDecl{}, []*silver.LocalVarDecl{}, []silver.Exp{}, []silver.Exp{},
		rt.None[*silver.Seqn](), silver.NoPosition, silver.NoInfo, silver.NoTrafos)
}

// SetAxiomNodes is `override def setAxiomNodes(axiomNodes: AxiomNodes): Unit = {}`.
func (*NoDependencyAnalyzer) SetAxiomNodes(axiomNodes *AxiomNodes) {}

// AddAssertionNode is `override def addAssertionNode(node: GeneralAssertionNode): Unit = {}`.
func (*NoDependencyAnalyzer) AddAssertionNode(node GeneralAssertionNode) {}

// AddAssumptionNode is `override def addAssumptionNode(node: GeneralAssumptionNode): Unit = {}`.
func (*NoDependencyAnalyzer) AddAssumptionNode(node GeneralAssumptionNode) {}

// AddAssumption is `override def addAssumption(assumption: Term, analysisInfos: AnalysisInfos, description: Option[String]): Option[Int] = None`.
func (*NoDependencyAnalyzer) AddAssumption(assumption Term, analysisInfos AnalysisInfos, description rt.Option[string]) rt.Option[int] {
	return rt.None[int]()
}

// CreateLabelNode is `override def createLabelNode(labelTerm: Var, sourceNodeId: Option[Int]): Option[LabelNode] = None`.
func (*NoDependencyAnalyzer) CreateLabelNode(labelTerm *Var, sourceNodeId rt.Option[int]) rt.Option[*LabelNode] {
	return rt.None[*LabelNode]()
}

// CreateAssertOrCheckNode is `override def createAssertOrCheckNode(term: Term, analysisInfos: AnalysisInfos, isCheck: Boolean): Option[GeneralAssertionNode] = None`.
func (*NoDependencyAnalyzer) CreateAssertOrCheckNode(term Term, analysisInfos AnalysisInfos, isCheck bool) rt.Option[GeneralAssertionNode] {
	return rt.None[GeneralAssertionNode]()
}

// AddAssertFalseNode is `override def addAssertFalseNode(isCheck: Boolean, analysisInfos: AnalysisInfos): Option[Int] = None`.
func (*NoDependencyAnalyzer) AddAssertFalseNode(isCheck bool, analysisInfos AnalysisInfos) rt.Option[int] {
	return rt.None[int]()
}

// AddInfeasibilityNode is `override def addInfeasibilityNode(isCheck: Boolean, analysisInfos: AnalysisInfos): Option[Int] = None`.
func (*NoDependencyAnalyzer) AddInfeasibilityNode(isCheck bool, analysisInfos AnalysisInfos) rt.Option[int] {
	return rt.None[int]()
}

// AddAssertionFailedNode is `override def addAssertionFailedNode(failedAssertion: Term, analysisInfos: AnalysisInfos): Option[Int] = None`.
func (*NoDependencyAnalyzer) AddAssertionFailedNode(failedAssertion Term, analysisInfos AnalysisInfos) rt.Option[int] {
	return rt.None[int]()
}

// AddDependency is `override def addDependency(source: Option[Int], dest: Option[Int]): Unit = {}`.
func (*NoDependencyAnalyzer) AddDependency(source rt.Option[int], dest rt.Option[int]) {}

// ProcessUnsatCoreAndAddDependencies is `override def processUnsatCoreAndAddDependencies(unsatCore: Seq[String], assertionId: Int): Unit = {}`.
func (*NoDependencyAnalyzer) ProcessUnsatCoreAndAddDependencies(unsatCore []string, assertionId int) {
}

// AddDependenciesForAbstractMembers is `override def addDependenciesForAbstractMembers(sourceExps: Seq[ast.Exp], targetExps: Seq[ast.Exp], analysisInfos: AnalysisInfos): Unit = {}`.
func (*NoDependencyAnalyzer) AddDependenciesForAbstractMembers(sourceExps []silver.Exp, targetExps []silver.Exp, analysisInfos AnalysisInfos) {
}

// BuildFinalGraph is `override def buildFinalGraph(): Option[DependencyGraph[IntraProcedural]] = None`.
func (*NoDependencyAnalyzer) BuildFinalGraph() rt.Option[*DependencyGraph[*IntraProcedural]] {
	return rt.None[*DependencyGraph[*IntraProcedural]]()
}

// AddCustomDependenciesBetweenMergeInfos is `override def addCustomDependenciesBetweenMergeInfos(sourceExps: Seq[Exp], targetExps: Seq[Exp]): Unit = {}`.
func (*NoDependencyAnalyzer) AddCustomDependenciesBetweenMergeInfos(sourceExps []silver.Exp, targetExps []silver.Exp) {
}
