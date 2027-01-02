// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.
//
// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/reporting/StatsCollector.scala,
// blob 409d0ab485dc79f47d75dfcc4dd20f8307339b18.
//
package reporting

import (
	"fmt"
	"maps"
	"os"
	"regexp"
	"strings"
	"sync"
	"syscall"

	ast "gobra-direct/ast/frontend"
	"gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
	"gobra-direct/viper/rt"
	vpr "gobra-direct/viper/silver"
)

type GobraNodeType string

const (
	GobraMethodDeclaration            GobraNodeType = "MethodDeclaration"
	GobraFunctionDeclaration          GobraNodeType = "FunctionDeclaration"
	GobraMethodSignature              GobraNodeType = "MethodSignature"
	GobraFunctionPredicateDeclaration GobraNodeType = "FunctionPredicateDeclaration"
	GobraMethodPredicateDeclaration   GobraNodeType = "MethodPredicateDeclaration"
	GobraMethodImplementationProof    GobraNodeType = "MethodImplementationProof"
	GobraMethodPredicateSignature     GobraNodeType = "MethodPredicateSignature"
	GobraPredicateConstructor         GobraNodeType = "PredicateConstructor"
	GobraPackage                      GobraNodeType = "Package"
	GobraProgram                      GobraNodeType = "Program"
)

type ViperNodeType string

const (
	ViperFunction  ViperNodeType = "Function"
	ViperPredicate ViperNodeType = "Predicate"
	ViperMethod    ViperNodeType = "Method"
	ViperDomain    ViperNodeType = "Domain"
)

const statsIndent = "  "

type StatsCollector struct {
	reporter  GobraReporter
	typeInfos sync.Map // task name -> StatsTypeInfo or scopedStatsStoredProjection

	// Kiama guards lazy tree relations and cached attributes with monitors, so
	// concurrent reports wait for each other. Their Go counterparts do not: the
	// tree is built without a lock and an attribute panics on an active key.
	// Serialize the collector's queries. Never acquired while holding mu.
	typeInfoMu sync.Mutex

	// Guard both indexes and the Viper member maps they share. A result can
	// arrive concurrently from each Silicon verification worker.
	mu                           sync.RWMutex
    sourceIndexes *sourceStatsMemberIndexes // selected suite only; native indexes remain nil
	memberMap                    map[string]*GobraMemberEntry
	viperMemberNameGobraMemberMap map[string]*GobraMemberEntry
}

func NewStatsCollector(reporter GobraReporter) *StatsCollector {
	return &StatsCollector{
		reporter:                     reporter,
		memberMap:                    make(map[string]*GobraMemberEntry),
		viperMemberNameGobraMemberMap: make(map[string]*GobraMemberEntry),
	}
}

// NewScopedSourceStatsCollector is selected only by the dormant actual
// source suite owner. This collector has ONE result-index representation;
// ordinary native member/reverse maps are never allocated or written.
func NewScopedSourceStatsCollector(reporter GobraReporter)*StatsCollector{
    return &StatsCollector{reporter:reporter,sourceIndexes:newSourceStatsMemberIndexes()}
}
func (s *StatsCollector) UsesScopedSourceIndexes()bool{return s!=nil&&s.sourceIndexes!=nil}

// Selected task events must carry their actual scope token, including
// events which have no relevant members. Do not silently accept an
// ordinary event into this source index domain.
func (s *StatsCollector) requireSourceIndexEvent(taskName string,lifetime *ScopedStatsTaskLifetime){
    if s.sourceIndexes!=nil&&(lifetime==nil||lifetime.collector!=s||lifetime.taskName!=taskName){
        panic(sourceStatsIndexUnavailable{"actual source Stats event token"})
    }
}

func (*StatsCollector) Name() string { return "StatsCollector" }

// StatsTypeInfo is the type-checker's read-only projection used by the collector.
// Its transitive query unwraps the external type info handles before returning.
type StatsTypeInfo interface {
	Tree() *sourcebase.Tree[ast.PNode]
	StatsTransitiveTypeInfos() []StatsTypeInfo
	EnclosingFunctionOrMethod(ast.PNode) (ast.PFunctionOrMethodDecl, bool)
	CodeRoot(ast.PNode) ast.PCodeRootWithScope
}

// StatsTypeCheckSuccessReport supplies a lazy TypeInfo projection without an import cycle
// between reporting and the concrete type-check success message.
type StatsTypeCheckSuccessReport interface {
	TypeCheckSuccessReport
	StatsTaskName() string
	StatsTypeInfo() StatsTypeInfo
}

// The scoped success variant carries a deferred owner-bound Stats thunk
// instead of projecting the still-incomplete public TypeInfo facade.
type DeferredStatsTypeCheckSuccessReport interface {
	TypeCheckSuccessReport
	StatsTaskName() string
    ScopedStatsTaskLifetime() *ScopedStatsTaskLifetime
	DeferredStatsProjection() DeferredStatsTaskProjection
}

// The existing query lock also serializes holder replacement/retirement.
// Store the exact success payload once, as before; a displaced deferred
// holder is retired once and cannot acquire future operations.
func (s *StatsCollector) storeStatsTypeInfo(task string, value any) {
	s.typeInfoMu.Lock()
	defer s.typeInfoMu.Unlock()
    if old,found:=s.typeInfos.Load(task);found{
        if _,scoped:=old.(scopedStatsStoredProjection);scoped {
            util.Violation("ordinary Stats success cannot replace a scoped request's holder")
        }
    }
	old,found:=s.typeInfos.Swap(task,value)
	if found {
		if prior,ok:=old.(DeferredStatsTaskProjection);ok { prior.RetireStatsTask() }
	}
}

func (s *StatsCollector) removeStatsTypeInfo(task string) {
	s.typeInfoMu.Lock()
	defer s.typeInfoMu.Unlock()
    if old,found:=s.typeInfos.Load(task);found{
        if _,scoped:=old.(scopedStatsStoredProjection);scoped {
            util.Violation("ordinary task-finished cannot retire a scoped request's holder")
        }
    }
	old,found:=s.typeInfos.LoadAndDelete(task)
	if found {
		if prior,ok:=old.(DeferredStatsTaskProjection);ok { prior.RetireStatsTask() }
	}
}

func (s *StatsCollector) Report(msg GobraMessage) {
	switch m := msg.(type) {
	case DeferredStatsTypeCheckSuccessReport:
        s.storeScopedStatsTypeInfo(m)
	case StatsTypeCheckSuccessReport:
        if s.sourceIndexes!=nil{panic(sourceStatsIndexUnavailable{"ordinary Stats success in selected collector"})}
		s.storeStatsTypeInfo(m.StatsTaskName(),m.StatsTypeInfo())
	case VerificationTaskFinishedMessage:
        s.requireSourceIndexEvent(m.TaskName,m.scopedLifetime)
        if m.scopedLifetime!=nil {
            s.retireScopedStatsTask(m.TaskName,m.scopedLifetime)
        } else {
            s.removeStatsTypeInfo(m.TaskName)
        }
	case GeneratedViperMessage:
        s.requireSourceIndexEvent(m.TaskName,m.scopedLifetime)
		// Scala filters the complete member vector before registering any result.
		var members []vpr.Member
		for _, member := range m.VprAst().Members() {
			if info, ok := member.Info().(*SourceVerifierInfo); ok && statsRelevantInfo(info) {
				members = append(members, member)
			}
		}
		for _, member := range members {
			s.addViperMember(m.TaskName, m.scopedLifetime,member, member.Info().(*SourceVerifierInfo), 0, false, false, true)
		}
	case GobraEntitySuccessMessage:
        s.requireSourceIndexEvent(m.TaskName,m.scopedLifetime)
		if statsRelevantInfo(m.Concerning) {
			s.addViperMember(m.TaskName, m.scopedLifetime,m.Entity, m.Concerning, m.Time, m.Cached, true, true)
		}
	case GobraEntityFailureMessage:
        s.requireSourceIndexEvent(m.TaskName,m.scopedLifetime)
		if statsRelevantInfo(m.Concerning) {
			s.addViperMember(m.TaskName, m.scopedLifetime,m.Entity, m.Concerning, m.Time, m.Cached, true, false)
		}
	}
	s.reporter.Report(msg)
}

func statsRelevantInfo(info *SourceVerifierInfo) bool {
	if info == nil {
		return false
	}
	// The internal AST imports reporting. Its built-in members are the internal
	// nodes with a built-in member tag; use that accessor without a cycle.
	_, builtIn := info.Node.(interface{ GetTag() base.BuiltInMemberTag })
	_, domain := info.PNode.(*ast.PDomainType)
	return !builtIn && !domain
}

func (s *StatsCollector) addViperMember(taskName string,lifetime *ScopedStatsTaskLifetime, member vpr.Member, source *SourceVerifierInfo, time vpr.Time, cached, verified, success bool) {
    var info GobraMemberInfo
    if lifetime!=nil {
        if lifetime.collector!=s||lifetime.taskName!=taskName {
            util.Violation("scoped Stats event has no matching collector/task lifetime")
        }
        // Hold the existing query/retirement lock through this admitted
        // source member event's projection and index update. A retired
        // token cannot read another holder, and replacement/retirement
        // cannot interleave between lookup and the actual projection.
        s.typeInfoMu.Lock()
        defer s.typeInfoMu.Unlock()
        if lifetime.retired{return}
        stored,found:=s.typeInfos.Load(taskName)
        holder,ok:=stored.(scopedStatsStoredProjection)
        if !found||!ok||holder.lifetime!=lifetime {
            util.Violation("scoped Stats event has no exact request holder")
        }
        // GetDeferredStatsMemberInformation would acquire typeInfoMu
        // again. Use its exact projection body on this held-lock path.
        info=holder.projection.ProjectStatsMemberInformation(source.PNode,member)
    } else {
        stored,found:=s.typeInfos.Load(taskName)
        util.ViolationCondition(found,func() string{return "No type info available for stats reporter"})
        if _,ok:=stored.(scopedStatsStoredProjection);ok {
            util.Violation("scoped Stats event requires its actual request lifetime")
        } else if deferred,ok:=stored.(DeferredStatsTaskProjection);ok {
            info=s.GetDeferredStatsMemberInformation(source.PNode,deferred,member)
        } else {
            info=s.GetMemberInformation(source.PNode,stored.(StatsTypeInfo),member)
        }
    }
	if info.IsBuiltIn {
		return
	}
    if s.sourceIndexes!=nil{
        // The actual projection above is still protected by this task's
        // real typeInfoMu. Evaluate the actual source member once, then
        // publish ONLY to its retained source indexes under result lock.
        s.requireSourceIndexEvent(taskName,lifetime)
        entry,known:=s.sourceIndexes.dependencies.memberEntry(member,taskName,info,time,cached,verified,success)
        if !known{panic(sourceStatsIndexUnavailable{"actual ViperMemberEntry source producer"})}
        s.mu.Lock()
        defer s.mu.Unlock()
        s.sourceIndexes.addResult(info,entry)
        return
    }
	// ViperMemberEntry evaluates name, ViperNodeType.withName, dependency
	// collection, then viperMemberHasBody in source constructor order.
	memberName := member.Name()
	kind := statsViperMemberKind(member)
	dependencies := make(map[string]struct{})
	for _, edge := range vpr.Edges_Dependencies(member) {
		if name, ok := statsVertexName(edge.F2); ok {
			dependencies[name] = struct{}{}
		}
	}
	s.addResult(info, ViperMemberEntry{
		MemberName: memberName, TaskName: taskName, Time: time, NodeType: kind,
		Dependencies: dependencies, Success: success, Cached: cached,
		FromImport: info.IsImported, HasBody: statsViperMemberHasBody(member), Verified: verified,
	})
}

func statsVertexName(vertex vpr.Vertex) (string, bool) {
	switch v := vertex.(type) {
	case *vpr.Vertices_Method:
		return v.MethodName(), true
	case *vpr.MethodSpec:
		return v.MethodName(), true
	case *vpr.Vertices_Function:
		return v.FunctionName(), true
	case *vpr.PredicateBody:
		return v.PredicateName(), true
	case *vpr.PredicateSig:
		return v.PredicateName(), true
	default:
		return "", false
	}
}

// statsViperMemberKind implements ViperNodeType.withName on the native
// Silver member classes, separately from the later body test.
func statsViperMemberKind(member vpr.Member) ViperNodeType {
	switch member.(type) {
	case *vpr.Method:
		return ViperMethod
	case *vpr.Predicate:
		return ViperPredicate
	case *vpr.Function:
		return ViperFunction
	case *vpr.Domain:
		return ViperDomain
	case *vpr.Field:
		// Scala Enumeration.withName has no Field value.
		panic(rt.NewNoSuchElementException("No value found for 'Field'"))
	default:
		util.Violation(fmt.Sprintf("unsupported Viper member kind: %T", member))
		return "" // Violation always panics.
	}
}

func statsViperMemberHasBody(member vpr.Member) bool {
	switch m := member.(type) {
	case *vpr.Method:
		// In Scala, body.get.nonEmpty is Iterable[Node].nonEmpty, not
		// Seqn.ss.nonEmpty: the iterator visits the Seqn itself first.
		return m.Body().IsDefined()
	case *vpr.Predicate:
		return m.Body().IsDefined()
	case *vpr.Function:
		return m.Body().IsDefined()
	default:
		return false
	}
}

// GetMemberInformation projects a frontend node using the type information of
// its original package, then attributes nested nodes to their code roots.
func (s *StatsCollector) GetMemberInformation(p ast.PNode, typeInfo StatsTypeInfo, member vpr.Member) GobraMemberInfo {
	s.typeInfoMu.Lock()
	defer s.typeInfoMu.Unlock()
	return s.getMemberInformation(p, typeInfo, member)
}

// getMemberInformation is the recursive body; the caller holds typeInfoMu.
func (s *StatsCollector) getMemberInformation(p ast.PNode, typeInfo StatsTypeInfo, member vpr.Member) GobraMemberInfo {
	owning := typeInfo
	if !treeContains(owning.Tree(), p) {
		owning = nil
		for _, imported := range typeInfo.StatsTransitiveTypeInfos() {
			if treeContains(imported.Tree(), p) {
				owning = imported
				break
			}
		}
		util.ViolationCondition(owning != nil, func() string { return "Couldn't find typeInfo for node " + p.FormattedShort() })
	}
	root := owning.Tree().OriginalRoot().(*ast.PPackage)
	pkgName := root.PackageClause.ID.Name
	pkg := root.Info
	pkgID := pkg.ID()
	builtIn := pkg.IsBuiltIn
	imported := typeInfo.Tree().OriginalRoot() != owning.Tree().OriginalRoot()
	if info, ok := statsMemberInfoFromNode(p, pkgID, pkgName, imported, builtIn); ok {
		return info
	}
	if _, ok := p.(*ast.PClosureDecl); ok {
		enclosing, found := owning.EnclosingFunctionOrMethod(p)
		if !found {
			panic(rt.NewNoSuchElementException("None.get"))
		}
		return s.getMemberInformation(enclosing, typeInfo, member)
	}
	return s.getMemberInformation(owning.CodeRoot(p), typeInfo, member)
}

type GobraMemberEntry struct {
	Info         GobraMemberInfo
	viperMembers map[string]ViperMemberEntry
	collector    *StatsCollector
}

func (e *GobraMemberEntry) AsJSON(prefix ...string) string {
	e.collector.mu.RLock()
	defer e.collector.mu.RUnlock()
	return e.asJSON(statsJSONPrefix(prefix))
}

func (e *GobraMemberEntry) asJSON(p string) string {
	pp := p + statsIndent
	ppp := pp + statsIndent
	viperMembers := make([]string, 0, len(e.viperMembers))
	for _, v := range e.viperMembers {
		viperMembers = append(viperMembers, v.AsJSON(ppp))
	}
	dependencyIDs := make(map[string]struct{})
	for _, dep := range e.dependencies() {
		dependencyIDs[dep.Info.ID()] = struct{}{}
	}
	dependencies := make([]string, 0, len(dependencyIDs))
	for id := range dependencyIDs {
		dependencies = append(dependencies, ppp+`"`+id+`"`)
	}
	info := e.Info
	// The source interpolates fields directly without JSON escaping.
	return statsStripMargin(fmt.Sprintf(`%[1]s{
|%[2]s"id": "%[3]s",
|%[2]s"pkgId": "%[4]s",
|%[2]s"pkg": "%[5]s",
|%[2]s"name": "%[5]s.%[6]s",
|%[2]s"args": "%[7]s",
|%[2]s"nodeType": "%[8]s",
|%[2]s"trusted": %[9]t,
|%[2]s"abstract": %[10]t,
|%[2]s"viperMembers": [
|%[11]s
|%[2]s],
|%[2]s"dependencies": [
|%[12]s
|%[2]s]
|%[1]s}`, p, pp, info.ID(), info.PkgID, info.Pkg, info.MemberName, info.Args, info.NodeType,
		info.IsTrusted, info.IsAbstractAndNotImported, strings.Join(viperMembers, ",\n"), strings.Join(dependencies, ",\n")))
}

func (e *GobraMemberEntry) Dependencies() map[GobraMemberInfo]*GobraMemberEntry {
	e.collector.mu.RLock()
	defer e.collector.mu.RUnlock()
	return e.dependencies()
}

func (e *GobraMemberEntry) dependencies() map[GobraMemberInfo]*GobraMemberEntry {
	// For equal info, entries have the same id and share the same Viper member
	// map. Key by info to match the source's case-class set equality, not
	// pointer identity or just id (different copies can disagree on abstract).
	deps := make(map[GobraMemberInfo]*GobraMemberEntry)
	for _, v := range e.viperMembers {
		for dep := range v.Dependencies {
			entry, ok := e.collector.viperMemberNameGobraMemberMap[viperMemberKey(v.TaskName, dep)]
			if ok && entry.Info.ID() != e.Info.ID() {
				deps[entry.Info] = entry
			}
		}
	}
	return deps
}

type ViperMemberEntry struct {
	MemberName   string
	TaskName     string
	Time         int64 // Silver reporter.Time is Scala Long, in milliseconds.
	NodeType     ViperNodeType
	Dependencies map[string]struct{}
	Success      bool
	Cached       bool
	FromImport   bool
	HasBody      bool
	Verified     bool
}

func (v ViperMemberEntry) ID() string { return viperMemberKey(v.TaskName, v.MemberName) }

func (v ViperMemberEntry) AsJSON(prefix ...string) string {
	p := statsJSONPrefix(prefix)
	return statsStripMargin(fmt.Sprintf(`%[1]s{
|%[2]s"name": "%[3]s",
|%[2]s"taskName": "%[4]s",
|%[2]s"time": %[5]d,
|%[2]s"nodeType": "%[6]s",
|%[2]s"success": %[7]t,
|%[2]s"cached": %[8]t,
|%[2]s"fromImport": %[9]t,
|%[2]s"hasBody": %[10]t,
|%[2]s"verified": %[11]t
|%[1]s}`, p, p+statsIndent, v.MemberName, v.TaskName, v.Time, v.NodeType, v.Success, v.Cached, v.FromImport, v.HasBody, v.Verified))
}

// Scala's stripMargin acts after interpolation, including on lines supplied
// by the interpolated values. Preserve line separators as it does.
func statsStripMargin(text string) string {
	var result strings.Builder
	for len(text) != 0 {
		end := strings.IndexAny(text, "\r\n")
		if end < 0 {
			end = len(text)
		} else {
			end++
			if text[end-1] == '\r' && end < len(text) && text[end] == '\n' {
				end++
			}
		}
		line := text[:end]
		margin := 0
		for margin < len(line) && line[margin] <= ' ' {
			margin++
		}
		if margin < len(line) && line[margin] == '|' {
			line = line[margin+1:]
		}
		result.WriteString(line)
		text = text[end:]
	}
	return result.String()
}

func statsJSONPrefix(prefix []string) string {
	if len(prefix) != 0 {
		return prefix[0]
	}
	return ""
}

type GobraMemberInfo struct {
	PkgID                    string
	Pkg                      string
	MemberName               string
	Args                     string
	NodeType                 GobraNodeType
	HasSpecification         bool
	IsTrusted                bool
	IsAbstractAndNotImported bool
	IsImported               bool
	IsBuiltIn                bool
}

func (i GobraMemberInfo) ID() string { return gobraMemberKey(i.PkgID, i.MemberName, i.Args) }

func gobraMemberKey(pkgID, memberName, args string) string { return pkgID + "." + memberName + args }

func viperMemberKey(taskName, memberName string) string { return taskName + "-" + memberName }

func (s *StatsCollector) addResult(info GobraMemberInfo, viper ViperMemberEntry) {
    if s.sourceIndexes!=nil{panic(sourceStatsIndexUnavailable{"ordinary result index in selected collector"})}
	s.mu.Lock()
	defer s.mu.Unlock()

	gobraID, viperID := info.ID(), viper.ID()
	if entry, ok := s.memberMap[gobraID]; ok {
		if prev, ok := entry.viperMembers[viperID]; ok {
			// Merge the Viper members that occur multiple times during a task (chopper).
			deps := make(map[string]struct{}, len(prev.Dependencies))
			maps.Copy(deps, prev.Dependencies)
			maps.Copy(deps, viper.Dependencies)
			entry.viperMembers[viperID] = ViperMemberEntry{
				MemberName:   prev.MemberName,
				TaskName:     prev.TaskName,
				Time:         prev.Time + viper.Time,
				NodeType:     prev.NodeType,
				Dependencies: deps,
				Success:      prev.Success && viper.Success,
				Cached:       prev.Cached || viper.Cached,
				FromImport:   prev.FromImport,
				HasBody:      prev.HasBody || viper.HasBody,
				Verified:     prev.Verified || (!viper.FromImport && viper.Verified && viper.HasBody),
			}
		} else {
			entry.viperMembers[viperID] = viper
		}
		newAbstract := entry.Info.IsAbstractAndNotImported || info.IsAbstractAndNotImported
		util.ViolationCondition(entry.Info.IsTrusted == info.IsTrusted, func() string {
			return "Same members with different trusted declarations found: \n " + gobraID
		})
		util.ViolationCondition(entry.Info.NodeType == info.NodeType, func() string {
			return "Same members with different node types found: \n " + gobraID
		})
		// Replace the memberMap value, not the info held by existing reverse
		// entries. The original copies share their Viper member map.
		replacement := *entry
		replacement.Info.IsAbstractAndNotImported = newAbstract
		s.memberMap[gobraID] = &replacement
	} else {
		s.memberMap[gobraID] = &GobraMemberEntry{info, map[string]ViperMemberEntry{viperID: viper}, s}
	}

	if other, ok := s.viperMemberNameGobraMemberMap[viperID]; ok {
		if other.Info.ID() != gobraID {
			util.Violation("Viper method corresponds to multiple gobra methods: " + viperID + ":\n " + other.Info.ID() + " \n" + gobraID)
		}
	} else {
		s.viperMemberNameGobraMemberMap[viperID] = s.memberMap[gobraID]
	}
}

// statsMemberInfoFromNode handles the concrete declarations after
// GetMemberInformation has found the owning TypeInfo. Unknown nodes (including
// closure declarations) require the enclosing-node queries in that method.
func statsMemberInfoFromNode(p ast.PNode, pkgID, pkgName string, imported, builtIn bool) (GobraMemberInfo, bool) {
	info := GobraMemberInfo{PkgID: pkgID, Pkg: pkgName, IsImported: imported, IsBuiltIn: builtIn}
	set := func(name string, args []ast.PParameter, kind GobraNodeType, spec *ast.PFunctionSpec, abstract func()bool) {
		info.MemberName = name
		info.Args = statsFormatParameters(args)
		info.NodeType = kind
		if spec != nil {
			info.HasSpecification = spec.Clauses.Len() != 0 || spec.TerminationMeasures.Len() != 0
			info.IsTrusted = spec.IsTrusted
		}
        // StatsCollector.scala297–344 computes body.isEmpty only
        // AFTER formatting args, hasFormalSpec and isTrusted.
        if abstract!=nil{info.IsAbstractAndNotImported=abstract()&&!imported}
	}
	switch n := p.(type) {
	case *ast.PFunctionDecl:
		set(n.Id.Name, n.Args.Values(), GobraFunctionDeclaration, n.Spec, func()bool{return !n.Body.IsDefined()})
	case *ast.PMethodDecl:
		set(statsReceiverType(n.Receiver).FormattedShort()+"."+n.Id.Name, n.Args.Values(), GobraMethodDeclaration, n.Spec, func()bool{return !n.Body.IsDefined()})
	case *ast.PMethodSig:
		set(n.Id.Name, n.Args.Values(), GobraMethodSignature, n.Spec, nil)
	case *ast.PFPredicateDecl:
		set(n.Id.Name, n.Args.Values(), GobraFunctionPredicateDeclaration, nil, func()bool{return !n.Body.IsDefined()})
	case *ast.PMPredicateDecl:
		set(statsReceiverType(n.Receiver).FormattedShort()+"."+n.Id.Name, n.Args.Values(), GobraMethodPredicateDeclaration, nil, func()bool{return !n.Body.IsDefined()})
	case *ast.PMethodImplementationProof:
		set("Impl_Proof."+n.Receiver.GetType().FormattedShort()+"."+n.Id.Name, n.Args.Values(), GobraMethodImplementationProof, nil, func()bool{return !n.Body.IsDefined()})
	case *ast.PMPredicateSig:
		set(n.Id.Name, n.Args.Values(), GobraMethodPredicateSignature, nil, nil)
	case *ast.PPredConstructor:
		switch base := n.Id.(type) {
		case *ast.PFPredBase:
			info.MemberName = base.Id.Name
		case *ast.PDottedBase:
			info.MemberName = base.GetID().Name
		default:
			panic(fmt.Sprintf("invalid predicate constructor base: %T", base))
		}
        // Source formatPredConstructorArgs first filters ALL Options,
        // then maps the retained Some cells through get.formattedShort.
        // This local read-only projection does not assert Vector identity.
        var defined []ast.SourceAstOption[ast.PExpression]
        for _,arg:=range n.Args.Values(){
            if arg.IsDefined(){defined=append(defined,arg)}
        }
        var args []string
        for _,arg:=range defined{args=append(args,arg.Get().FormattedShort())}
		info.Args = statsFormatArgs(args)
		info.NodeType = GobraPredicateConstructor
	case *ast.PProgram:
		info.MemberName = pkgID + "_program_init"
		info.NodeType = GobraProgram
		info.HasSpecification = true
	case *ast.PPackage:
		info.MemberName = pkgID + "_package_init"
		info.NodeType = GobraPackage
	default:
		return GobraMemberInfo{}, false
	}
	return info, true
}

func statsReceiverType(receiver ast.PReceiver) ast.PMethodRecvType {
	switch r := receiver.(type) {
	case *ast.PNamedReceiver:
		return r.Typ
	case *ast.PUnnamedReceiver:
		return r.Typ
	default:
		panic(fmt.Sprintf("invalid method receiver: %T", receiver))
	}
}

func statsFormatParameters(params []ast.PParameter) string {
	args := make([]string, 0, len(params))
	for _, param := range params {
		args = append(args, param.GetType().FormattedShort())
	}
	return statsFormatArgs(args)
}

// Java's default \s adds vertical tab to Go regexp's ASCII space class.
var statsArgWhitespace = regexp.MustCompile(`[\t\n\x0b\f\r ]+`)

func statsFormatArgs(args []string) string {
	return statsArgWhitespace.ReplaceAllString("("+strings.Join(args, ", ")+")", " ")
}

// treeContains recovers only Kiama's NodeNotInTreeException equivalent.
func treeContains(tree *sourcebase.Tree[ast.PNode], p ast.PNode) (contains bool) {
	defer func() {
		if failure := recover(); failure != nil {
			if _, ok := failure.(*sourcebase.NodeNotInTreeError); !ok {
				panic(failure)
			}
			contains = false
		}
	}()
	return tree.WhenContains(p, func() any { return true }).(bool)
}

func (s *StatsCollector) getNonImportedMembers() []*GobraMemberEntry {
	var members []*GobraMemberEntry
	for _, member := range s.memberMap {
		for _, viper := range member.viperMembers {
			if !viper.FromImport {
				members = append(members, member)
				break
			}
		}
	}
	return members
}

func (s *StatsCollector) getNonImportedVerifiedMembers() []*GobraMemberEntry {
	var members []*GobraMemberEntry
	for _, member := range s.memberMap {
		for _, viper := range member.viperMembers {
			if !viper.FromImport && viper.Verified {
				members = append(members, member)
				break
			}
		}
	}
	return members
}

func (s *StatsCollector) GetNumberOfCachedViperMembers() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
    if s.sourceIndexes!=nil{return s.sourceIndexes.numberOfCachedViperMembers()}
	count := 0
	for _, member := range s.memberMap {
		for _, viper := range member.viperMembers {
			if viper.Cached {
				count++
			}
		}
	}
	return count
}

func (s *StatsCollector) GetNumberOfCacheableViperMembers() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
    if s.sourceIndexes!=nil{return s.sourceIndexes.numberOfCacheableViperMembers()}
	count := 0
	for _, member := range s.memberMap {
		for _, viper := range member.viperMembers {
			if viper.HasBody && viper.NodeType == ViperMethod {
				count++
			}
		}
	}
	return count
}

func (s *StatsCollector) GetNumberOfVerifiableMembers() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
    if s.sourceIndexes!=nil{return s.sourceIndexes.numberOfVerifiableMembers()}
	count := 0
	for _, member := range s.getNonImportedMembers() {
		switch member.Info.NodeType {
		case GobraMethodDeclaration, GobraFunctionDeclaration, GobraMethodSignature:
			count++
		}
	}
	return count
}

func (s *StatsCollector) GetNumberOfSpecifiedMembers() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
    if s.sourceIndexes!=nil{return s.sourceIndexes.numberOfSpecifiedMembers()}
	count := 0
	for _, member := range s.getNonImportedVerifiedMembers() {
		if member.Info.HasSpecification {
			count++
		}
	}
	return count
}

func (s *StatsCollector) GetNumberOfSpecifiedMembersWithAssumptions() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
    if s.sourceIndexes!=nil{return s.sourceIndexes.numberOfSpecifiedMembersWithAssumptions()}
	count := 0
	for _, member := range s.getNonImportedVerifiedMembers() {
		if (member.Info.IsAbstractAndNotImported || member.Info.IsTrusted) && member.Info.HasSpecification {
			count++
		}
	}
	return count
}

func (s *StatsCollector) GetTimeoutErrorsForNonFinishedTasks() []*TimeoutError {
	s.mu.RLock()
	defer s.mu.RUnlock()
    if s.sourceIndexes!=nil{return s.sourceTimeoutErrorsForNonFinishedTasks(s.sourceIndexes)}
	var errs []*TimeoutError
	for _, member := range s.memberMap {
		for _, viper := range member.viperMembers {
			if _, active := s.typeInfos.Load(viper.TaskName); active && !viper.FromImport && !viper.Verified && viper.HasBody {
				errs = append(errs, timeoutError(member))
				break
			}
		}
	}
	return errs
}

func (s *StatsCollector) GetTimeoutErrors(taskName string) []*TimeoutError {
	s.mu.RLock()
	defer s.mu.RUnlock()
    if s.sourceIndexes!=nil{return s.sourceIndexes.timeoutErrors(taskName)}
	var errs []*TimeoutError
	for _, member := range s.memberMap {
		for _, viper := range member.viperMembers {
			if viper.TaskName == taskName && !viper.FromImport && !viper.Verified && viper.HasBody {
				errs = append(errs, timeoutError(member))
				break
			}
		}
	}
	return errs
}

func timeoutError(member *GobraMemberEntry) *TimeoutError {
	return NewTimeoutError("The verification of member " + member.Info.ID() + " did not terminate")
}

// WriteJSONReportToFile uses Unix java.io.File path and access semantics, and
// the same Commons IO write translation as FileWriterReporter.
func (s *StatsCollector) WriteJSONReportToFile(file string) bool {
	// File normalizes duplicate and trailing slashes without resolving dot segments.
	absolute := strings.HasPrefix(file, "/")
	file = strings.Join(strings.FieldsFunc(file, func(r rune) bool { return r == '/' }), "/")
	if absolute {
		file = "/" + file
	}

	const writeOK = 2 // W_OK
	_, statErr := os.Stat(file)
	canWrite := statErr == nil && syscall.Access(file, writeOK) == nil
	if !canWrite {
		slash := strings.LastIndexByte(file, '/')
		if slash < 0 || file == "/" {
			// getParentFile returns null, not the current working directory.
			panic("java.lang.NullPointerException")
		}
		parent := file[:slash]
		if slash == 0 {
			parent = "/"
		}
		canWrite = syscall.Access(parent, writeOK) == nil
	}
	if canWrite {
		if err := (reporterFileOutput{}).WriteStringToFileUTF8(file, s.GetJSONReport()); err != nil {
			panic(err)
		}
	}
	return canWrite
}

func (s *StatsCollector) GetJSONReport() string {
	s.mu.RLock()
	defer s.mu.RUnlock()
    if s.sourceIndexes!=nil{return s.sourceIndexes.jsonReport()}
	members := make([]string, 0, len(s.memberMap))
	for _, member := range s.memberMap {
		members = append(members, member.asJSON(statsIndent))
	}
	return statsStripMargin("[\n|" + strings.Join(members, ", \n") + "\n|]")
}

// GetMessagesAboutDependencies compares dependency packages with Config.PackageInfoInputMap.
// The caller passes the map rather than Config to avoid a frontend import cycle.
func GetMessagesAboutDependencies[S any](s *StatsCollector, pkgID string, packageInputs map[*sourcebase.PackageInfo][]S) map[string]struct{} {
    if s.sourceIndexes!=nil{panic(sourceStatsIndexUnavailable{"ordinary warning query in selected collector"})}
	verified := make(map[string]struct{}, len(packageInputs))
	for pkg := range packageInputs {
		verified[pkg.ID()] = struct{}{}
	}
	return s.messagesAboutDependencies(pkgID, verified)
}

// messagesAboutDependencies implements the warning logic once the caller has
// projected Config.packageInfoInputMap's keys to package IDs.
func (s *StatsCollector) messagesAboutDependencies(pkgID string, verifiedPackageIDs map[string]struct{}) map[string]struct{} {
	s.mu.RLock()
	defer s.mu.RUnlock()
	warnings := make(map[string]struct{})
	for _, member := range s.memberMap {
		if member.Info.PkgID != pkgID {
			continue
		}
		name := member.Info.Pkg + "." + member.Info.MemberName + member.Info.Args
		for info := range member.dependencies() {
			depName := info.Pkg + "." + info.MemberName + info.Args
			switch {
			case info.IsTrusted:
				warnings["Member " + name + " depends on trusted member " + depName + "\n"] = struct{}{}
			case info.IsAbstractAndNotImported:
				warnings["Member " + name + " depends on abstract member " + depName + "\n"] = struct{}{}
			case len(verifiedPackageIDs) != 0:
				if _, ok := verifiedPackageIDs[info.PkgID]; !ok {
					warnings["Depending on imported package that is not verified: "+info.PkgID] = struct{}{}
				}
			}
		}
	}
	return warnings
}

// Actual source suite passes its retained Config source keys, not a
// native key set. The mutable dependency Set never escapes this lock;
// only its final immutable warning strings in source iterator order.
func (s *StatsCollector) SourceMessagesAboutDependencies(pkgID string,packageKeys []*sourcebase.PackageInfo)[]string{
    if s==nil||s.sourceIndexes==nil{panic(sourceStatsIndexUnavailable{"source collector warning owner"})}
    s.mu.RLock()
    defer s.mu.RUnlock()
    return s.sourceIndexes.messagesAboutDependencies(pkgID,packageKeys)
}
