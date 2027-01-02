// Pinned Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06:
// Info.scala:145-165,329-351. Dormant retained typed source task metadata.
package info

import (
    "slices"
    "unicode/utf8"

    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend"
    "gobra-direct/viper/deps/scalachamp"
)

// ScopedTypeCheckTaskProvenance is captured from the actual task's
// sequentialPrecompute identity and vector. It is immutable after creation;
// callers cannot replace the ordered vector through Dependencies(). The
// original package is the source task's retained AST, not a reconstructed
// package or the later predicate-rewritten tree.
type ScopedTypeCheckTaskProvenance struct {
    task frontend.AbstractPackage
    original *ast.PPackage
    dependencies []frontend.AbstractImport
}

// Read the retained source program import vectors without forcing a new
// lazy PPackage.imports on the rewritten package. The three sealed source
// importPath getters are actual constructor fields.
func scopedTaskDependencyVector(task frontend.AbstractPackage,pkg *ast.PPackage) ([]frontend.AbstractImport,bool) {
    if pkg==nil || pkg.Info==nil || pkg.PackageClause==nil { return nil,false }
    var result []frontend.AbstractImport
    switch task.(type) {
    case frontend.BuiltInPackage:
    case frontend.RegularPackage:
        result=append(result,frontend.BuiltInImport{})
    default:return nil,false
    }
    for _,program:=range pkg.Programs.Values() {
        if program==nil { return nil,false }
        for _,importNode:=range program.Imports.Values() {
            var path string
            switch n:=importNode.(type) {
            case *ast.PExplicitQualifiedImport:
                if n==nil{return nil,false};path=n.Path
            case *ast.PImplicitQualifiedImport:
                if n==nil{return nil,false};path=n.Path
            case *ast.PUnqualifiedImport:
                if n==nil{return nil,false};path=n.Path
            default:return nil,false
            }
            if !utf8.ValidString(path){return nil,false}
            result=append(result,frontend.RegularImport{ImportPath:path})
        }
    }
    return result,true
}

// Only the actual scoped task bridge calls this constructor with the
// captured sequentialPrecompute tuple and task identity. Verify the exact
// vector before admitting it; the source abstract package determines the
// synthetic built-in import, not the package's metadata flag.
func NewScopedTypeCheckTaskProvenance(task frontend.AbstractPackage,pkg *ast.PPackage,dependencies []frontend.AbstractImport) (*ScopedTypeCheckTaskProvenance,bool) {
    expected,known:=scopedTaskDependencyVector(task,pkg)
    if !known || !slices.Equal(expected,dependencies){ return nil,false }
    return &ScopedTypeCheckTaskProvenance{task:task,original:pkg,dependencies:slices.Clone(dependencies)},true
}

func (p *ScopedTypeCheckTaskProvenance) MatchesOriginalPackage(pkg *ast.PPackage) bool {
    if p==nil||pkg==nil||p.original!=pkg { return false }
    expected,known:=scopedTaskDependencyVector(p.task,pkg)
    return known&&slices.Equal(expected,p.dependencies)
}

// ScopedRewrittenTaskProvenance is the immutable constructor-stage
// witness. Only the actual newly rewritten package selected by the
// generation's construct closure is bound, and that exact pointer is
// retained through fresh factory, unpublished owner and readiness checks.
// A matching header/import vector alone cannot admit another AST pointer.
// The actual successful source Map is immutable. Copies of this value
// share retained source key/value occurrences without exposing mutable
// CHAMP nodes; native lookup projections are not its authority.
type ScopedSourceDependencies = scalachamp.Map[frontend.AbstractImport,ExternalTypeInfo]

type ScopedRewrittenTaskProvenance struct {
    original *ScopedTypeCheckTaskProvenance
    rewritten *ast.PPackage
    sourceDependencies ScopedSourceDependencies
}

func (p *ScopedTypeCheckTaskProvenance) BindRewrittenPackage(pkg *ast.PPackage,source ScopedSourceDependencies) (*ScopedRewrittenTaskProvenance,bool) {
    // The source rewrite preserves PackageClause, Info and program import
    // vectors. The caller supplies only the actual result of the source
    // rewrite in the generation's fresh construct closure.
    if p==nil||!p.MatchesOriginalPackage(p.original)||pkg==nil||pkg==p.original||
        p.original.Info!=pkg.Info||p.original.PackageClause!=pkg.PackageClause||p.original.Positions!=pkg.Positions||
        p.original.Programs.Len()!=pkg.Programs.Len() { return nil,false }
    expected,known:=scopedTaskDependencyVector(p.task,pkg)
    if !known||!slices.Equal(expected,p.dependencies){return nil,false}
    // PredicateConstructorRewriter replaces declarations and preserves the
    // actual per-program header fields. The rewrite itself has already
    // constructed and positioned the new nodes; this check adds no I/O,
    // position updates, lazy getters or structural comparison of AST bodies.
    for i,program:=range pkg.Programs.Values() {
        old:=p.original.Programs.At(i)
        if old==nil||program==nil||old==program||old.PackageClause!=program.PackageClause||
            old.PkgInvariants!=program.PkgInvariants||old.Friends!=program.Friends||old.Imports!=program.Imports||
            !slices.Equal(old.PkgInvariants.Values(),program.PkgInvariants.Values())||!slices.Equal(old.Imports.Values(),program.Imports.Values())||
            !slices.Equal(old.Friends.Values(),program.Friends.Values()){return nil,false}
    }
    // Source result is bound once on the same construction path as the
    // newly rewritten root. Verify exact source key census against the
    // original task's occurrence vector, not an arbitrary imported map.
    if !source.Valid(){return nil,false}
    expectedKeys:=make(map[frontend.AbstractImport]struct{})
    for _,key:=range p.dependencies{expectedKeys[key]=struct{}{}}
    if source.Len()!=len(expectedKeys)||!source.Each(func(entry scalachamp.MapEntry[frontend.AbstractImport,ExternalTypeInfo])bool{
        switch entry.Key.(type){
        case frontend.BuiltInImport,frontend.RegularImport:
        default:return false
        }
        if _,present:=expectedKeys[entry.Key];!present{return false}
        return entry.Value!=nil
    }){return nil,false}
    return &ScopedRewrittenTaskProvenance{original:p,rewritten:pkg,sourceDependencies:source},true
}

func (p *ScopedRewrittenTaskProvenance) MatchesRewrittenPackage(pkg *ast.PPackage) bool {
    return p!=nil&&p.original!=nil&&pkg!=nil&&p.rewritten==pkg
}

func (p *ScopedRewrittenTaskProvenance) MatchesDependencyKeys(deps map[frontend.AbstractImport]ExternalTypeInfo) bool {
    source,ok:=p.SourceDependencies()
    return ok&&source.Len()==len(deps)&&p.original.MatchesDependencyKeys(deps)&&
        source.Each(func(entry scalachamp.MapEntry[frontend.AbstractImport,ExternalTypeInfo])bool{
            _,present:=deps[entry.Key]
            return present
        })
}

func (p *ScopedRewrittenTaskProvenance) SourceDependencies() (ScopedSourceDependencies,bool) {
    if p==nil||p.original==nil||p.rewritten==nil||!p.sourceDependencies.Valid(){
        return ScopedSourceDependencies{},false
    }
    return p.sourceDependencies,true
}

func (p *ScopedRewrittenTaskProvenance) Dependencies() []frontend.AbstractImport {
    if p==nil{return nil}
    return p.original.Dependencies()
}

func (p *ScopedTypeCheckTaskProvenance) MatchesDependencyKeys(deps map[frontend.AbstractImport]ExternalTypeInfo) bool {
    if p==nil||p.original==nil{return false}
    seen:=make(map[frontend.AbstractImport]bool,len(deps))
    for _,key:=range p.dependencies {
        if seen[key]{continue}
        if _,exists:=deps[key];!exists{return false}
        seen[key]=true
    }
    return len(seen)==len(deps)
}

func (p *ScopedTypeCheckTaskProvenance) Dependencies() []frontend.AbstractImport {
    if p==nil{return nil}
    return slices.Clone(p.dependencies)
}
