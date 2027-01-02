// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// src/main/scala/viper/gobra/translator/library/outlines/OutlinesImpl.scala.
//
// Status: whole-source-uncompiled. Source-only translation; not built, tested or formatted.
//
// Every Viper name is bound to the flat gobra-direct/viper/silver package, as in outlines.go and translator/util.
//
// The order of arguments and results is the iteration order of Scala's Set[LocalVar], reproduced by scalaSet.
// Set order and hashing follow the Scala 2.13.18 library (Set.scala, HashSet.scala, MurmurHash3.scala), copyright
// EPFL and Lightbend, Inc. dba Akka, licensed under Apache License 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
package outlines

import (
	"cmp"
	"fmt"
	"math/bits"
	"slices"
	"unicode/utf16"

	"gobra-direct/translator/util"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util/scalasilver"
	gobrautil "gobra-direct/util"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// One immutable cell of the actual generatedMembers Scala List.
type outlineMemberCons struct{
    head silver.Member
    tail *outlineMemberCons
}

// OutlinesImpl mirrors class OutlinesImpl extends Outlines.
type OutlinesImpl struct {
	// generatedMembers is kept newest first, matching Scala's `generatedMembers ::= ...` prepend.
	generatedMembers *outlineMemberCons
}

// NewOutlinesImpl constructs an OutlinesImpl with no generated members.
func NewOutlinesImpl() *OutlinesImpl {
	return &OutlinesImpl{}
}

// Finalize emits every generated member to addMemberFn, in list order.
func (o *OutlinesImpl) Finalize(addMemberFn func(silver.Member)) {
	for cell:=o.generatedMembers;cell!=nil;cell=cell.tail {
		addMemberFn(cell.head)
	}
}

// Outline moves body into a generated method and returns a call to it. See the Scala documentation in the
// source file for the transformation: arguments := free(BODY) + free(PRE) + (free(POST) - modified(BODY)),
// results := modified(BODY) intersect free(BODY).
func (o *OutlinesImpl) Outline(
	name string,
	pres []silver.Exp,
	posts []silver.Exp,
	annotations []gobrautil.BackendAnnotation,
	body silver.Stmt,
	trusted bool,
	pos silver.Position,
	info silver.Info,
	errT silver.ErrorTrafo,
) silver.Stmt {
	arguments, results := outlineVars(pres, posts, body)

	formals := renameLocalVars(arguments, "$in")
	returns := renameLocalVars(results, "$out")

	actualBody := rt.None[*silver.Seqn]()
	if !trusted {
		var stmts []silver.Stmt
		// Scala: (arguments zip formals).map { case (l, r) => LocalVarAssign(l, r) }
		for i, l := range arguments {
			stmts = append(stmts, silver.NewLocalVarAssign(l, formals[i], l.Pos(), l.Info(), l.ErrT()))
		}
		stmts = append(stmts, rt.As[silver.Stmt](body.Transform(labelledOldToOld, silver.Traverse.Innermost())))
		// Scala: (returns zip results).map { case (l, r) => LocalVarAssign(l, r) }
		for i, l := range returns {
			stmts = append(stmts, silver.NewLocalVarAssign(l, results[i], l.Pos(), l.Info(), l.ErrT()))
		}
		actualBody = rt.Some(silver.NewSeqn(stmts, localVarsAsDeclarations(arguments), body.Pos(), body.Info(), body.ErrT()))
	}

	actualPres := make([]silver.Exp, len(pres))
	for i, e := range pres {
		actualPres[i] = subst(e, arguments, formals)
	}

	actualPosts := make([]silver.Exp, len(posts))
	for i, e := range posts {
		replacedOlds := rt.As[silver.Exp](e.Transform(func(n silver.Node) (silver.Node, bool) {
			if lold, ok := n.(*silver.LabelledOld); ok {
				return silver.NewOld(subst(lold.Exp(), arguments, formals), lold.Pos(), lold.Info(), lold.ErrT()), true
			}
			return nil, false
		}, silver.Traverse.Innermost()))
		replacedResults := subst(replacedOlds, results, returns)
		actualPosts[i] = subst(replacedResults, arguments, formals)
	}

	annotatedInfo := util.AttachAnnotations(annotations, info)
	method := silver.NewMethod(
		name,
		toVarDecls(formals),
		toVarDecls(returns),
		actualPres,
		actualPosts,
		actualBody,
		pos, annotatedInfo, errT,
	)
	o.generatedMembers = &outlineMemberCons{head:method,tail:o.generatedMembers}

	return silver.NewMethodCall(name, localVarsAsExps(arguments), results, pos, info, errT)
}

// OutlineWithoutBody generates a bodiless method over `arguments` and returns a call to it.
func (o *OutlinesImpl) OutlineWithoutBody(
	name string,
	pres []silver.Exp,
	posts []silver.Exp,
	annotations []gobrautil.BackendAnnotation,
	arguments []*silver.LocalVar,
	modifies []*silver.LocalVar,
	pos silver.Position,
	info silver.Info,
	errT silver.ErrorTrafo,
) silver.Stmt {
	results := modifies

	returns := renameLocalVars(results, "$out")
	actualPosts := make([]silver.Exp, len(posts))
	for i, e := range posts {
		actualPosts[i] = rt.As[silver.Exp](subst(e, results, returns).Transform(labelledOldToOld, silver.Traverse.Innermost()))
	}

	annotatedInfo := util.AttachAnnotations(annotations, info)
	method := silver.NewMethod(
		name,
		toVarDecls(arguments),
		toVarDecls(returns),
		pres,
		actualPosts,
		rt.None[*silver.Seqn](),
		pos, annotatedInfo, errT,
	)
	o.generatedMembers = &outlineMemberCons{head:method,tail:o.generatedMembers}

	return silver.NewMethodCall(name, localVarsAsExps(arguments), results, pos, info, errT)
}

// labelledOldToOld is Scala's `{ case lold: LabelledOld => Old(lold.exp)(lold.pos, lold.info, lold.errT) }`.
func labelledOldToOld(n silver.Node) (silver.Node, bool) {
	if lold, ok := n.(*silver.LabelledOld); ok {
		return silver.NewOld(lold.Exp(), lold.Pos(), lold.Info(), lold.ErrT()), true
	}
	return nil, false
}

// subst is Scala's `import vpr.utility.Expressions.{instantiateVariables => subst}`.
func subst(e silver.Exp, from, to []*silver.LocalVar) silver.Exp {
	return silver.Expressions.InstantiateVariables(e, localVarsAsAbstract(from), localVarsAsExps(to))
}

// freeLocalVars collects the free variables of es. Only LocalVar is kept; Result and LocalVarWithVersion also
// implement silver.AbstractLocalVar.
func freeLocalVars(es []silver.Exp) scalaSet[*silver.LocalVar] {
	var out scalaSet[*silver.LocalVar]
	for _, e := range es {
		free := toScalaSet(silver.Expressions.FreeVariables(e).ToSeq())
		var locals []*silver.LocalVar
		for _, x := range free.elems {
			if lv, ok := x.(*silver.LocalVar); ok {
				locals = append(locals, lv)
			}
		}
		out = out.concat(newScalaSet(locals, free.isHashSet))
	}
	return out
}

// outlineVars computes (arguments, results) of an outline:
//
//	arguments := free(BODY) + free(PRE) + (free(POST) - modified(BODY))
//	results   := modified(BODY) intersect free(BODY)
func outlineVars(pres, posts []silver.Exp, body silver.Stmt) ([]*silver.LocalVar, []*silver.LocalVar) {
	bodyFree := toScalaSet(util.UndeclLocalVarsGobraCopy(body))
	preFree := freeLocalVars(pres)
	postFree := freeLocalVars(posts)
	modified := toScalaSet(body.WrittenVars())
	postOnly := postFree.filter(func(x *silver.LocalVar) bool { return !modified.contains(x) })
	return bodyFree.concat(preFree).concat(postOnly).elems, modified.filter(bodyFree.contains).elems
}

// scalaSet is a Scala immutable Set whose elems are distinct and in iteration order. Sets of up to four elements
// (Set1 to Set4) iterate in insertion order. Adding a fifth element turns the set into a HashSet, which iterates in
// hash order and remains a HashSet when filtering leaves four elements or fewer.
type scalaSet[T any] struct {
	elems     []T
	isHashSet bool
}

// newScalaSet makes a set of distinct elements, given in insertion order.
func newScalaSet[T any](elems []T, isHashSet bool) scalaSet[T] {
	if isHashSet {
		elems = hashSetOrder(elems)
	}
	return scalaSet[T]{elems, isHashSet}
}

// toScalaSet is Seq.toSet.
func toScalaSet[T any](xs []T) scalaSet[T] {
	distinct := rt.Distinct(xs)
	return newScalaSet(distinct, len(distinct) > 4)
}

func (s scalaSet[T]) contains(x T) bool {
	return slices.ContainsFunc(s.elems, func(y T) bool { return rt.Equal(x, y) })
}

func (s scalaSet[T]) filter(p func(T) bool) scalaSet[T] {
	var kept []T
	for _, x := range s.elems {
		if p(x) {
			kept = append(kept, x)
		}
	}
	return newScalaSet(kept, s.isHashSet)
}

// concat is `s ++ o`. Equal variables can differ in position, info and errT, so it matters which one is kept: that
// of s, except that merging two HashSets keeps that of o if o stores it at a deeper trie level.
func (s scalaSet[T]) concat(o scalaSet[T]) scalaSet[T] {
	var levels, otherLevels []int
	if s.isHashSet && o.isHashSet {
		levels, otherLevels = trieLevels(improvedHashes(s.elems)), trieLevels(improvedHashes(o.elems))
	}
	elems := slices.Clone(s.elems)
	for j, y := range o.elems {
		i := slices.IndexFunc(s.elems, func(x T) bool { return rt.Equal(x, y) })
		if i < 0 {
			elems = append(elems, y)
		} else if levels != nil && levels[i] < otherLevels[j] {
			elems[i] = y
		}
	}
	return newScalaSet(elems, s.isHashSet || len(elems) > 4)
}

// A HashSet is a trie (CHAMP) that consumes trieBits hash bits per level, lowest bits first. An element is stored at
// the first level where no other element shares its hash bits so far; equal hashes end up at collisionLevel.
const (
	trieBits       = 5
	collisionLevel = 7
)

// divergence returns the first trie level at which two improved hashes differ.
func divergence(a, b uint32) int {
	if a == b {
		return collisionLevel
	}
	return bits.TrailingZeros32(a^b) / trieBits
}

// trieLevels returns the level at which a HashSet with these improved hashes stores each of them.
func trieLevels(hashes []uint32) []int {
	levels := make([]int, len(hashes))
	for i, a := range hashes {
		for j, b := range hashes {
			if i != j {
				levels[i] = max(levels[i], divergence(a, b))
			}
		}
	}
	return levels
}

// hashSetOrder returns distinct elements in the iteration order of a HashSet: every trie node yields its own elements
// before those of its child nodes, both by ascending hash bits. Elements with equal hashes keep their order.
func hashSetOrder[T any](elems []T) []T {
	hashes := improvedHashes(elems)
	levels := trieLevels(hashes)
	order := make([]int, len(elems))
	for i := range order {
		order[i] = i
	}
	slices.SortStableFunc(order, func(i, j int) int {
		level := divergence(hashes[i], hashes[j])
		if level == collisionLevel {
			return 0
		}
		iStored, jStored := levels[i] == level, levels[j] == level
		if iStored != jStored {
			if iStored {
				return -1
			}
			return 1
		}
		shift := level * trieBits
		return cmp.Compare(hashes[i]>>shift&(1<<trieBits-1), hashes[j]>>shift&(1<<trieBits-1))
	})
	out := make([]T, len(elems))
	for i, k := range order {
		out[i] = elems[k]
	}
	return out
}

// improvedHashes applies scala.collection.Hashing.improve to the hash of each element.
func improvedHashes[T any](elems []T) []uint32 {
	out := make([]uint32, len(elems))
	for i, x := range elems {
		h := scalaHash(x)
		h += ^(h << 9)
		h ^= h >> 14
		h += h << 4
		out[i] = h ^ h>>10
	}
	return out
}

// scalaHash is Scala's `##` for the values that make up a Silver variable: strings, maps, case classes and case
// objects. rt.Hash does not compute Scala's hash values.
func scalaHash(a any) uint32 {
	switch x := a.(type) {
	case string:
		// java.lang.String.hashCode
		var h uint32
		for _, c := range utf16.Encode([]rune(x)) {
			h = 31*h + uint32(c)
		}
		return h
	case rt.AnyMap:
		// MurmurHash3.mapHash
		var sum, xor uint32
		product := uint32(1)
		entries := x.AnyEntries()
		for _, e := range entries {
			h := caseClassHash("Tuple2", e.F1, e.F2)
			sum += h
			xor ^= h
			product *= h | 1
		}
		h := murmurMix(murmurMix(scalaHash("Map"), sum), xor)
		return murmurFinalize(murmurMixLast(h, product), len(entries))
	case rt.Product:
		return caseClassHash(x.ProductPrefix(), x.ProductElements()...)
	}
	panic(fmt.Sprintf("scalaHash: no Scala hash known for %T", a))
}

// caseClassHash is the hashCode that scalac generates for a case class. Only the first parameter list counts, so
// position, info and errT do not. A case object hashes like its name.
func caseClassHash(name string, args ...any) uint32 {
	if len(args) == 0 {
		return scalaHash(name)
	}
	h := murmurMix(0xcafebabe, scalaHash(name))
	for _, arg := range args {
		h = murmurMix(h, scalaHash(arg))
	}
	return murmurFinalize(h, len(args))
}

func murmurMix(h, data uint32) uint32 {
	return bits.RotateLeft32(murmurMixLast(h, data), 13)*5 + 0xe6546b64
}

func murmurMixLast(h, data uint32) uint32 {
	return h ^ bits.RotateLeft32(data*0xcc9e2d51, 15)*0x1b873593
}

func murmurFinalize(h uint32, length int) uint32 {
	h ^= uint32(length)
	h ^= h >> 16
	h *= 0x85ebca6b
	h ^= h >> 13
	h *= 0xc2b2ae35
	return h ^ h>>16
}

// renameLocalVars copies each variable with its name suffixed (Scala `v.copy(name = s"${v.name}$suffix")`).
func renameLocalVars(vs []*silver.LocalVar, suffix string) []*silver.LocalVar {
	out := make([]*silver.LocalVar, len(vs))
	for i, v := range vs {
		out[i] = silver.NewLocalVar(v.Name()+suffix, v.Typ(), v.Pos(), v.Info(), v.ErrT())
	}
	return out
}

func toVarDecls(vs []*silver.LocalVar) []*silver.LocalVarDecl {
	out := make([]*silver.LocalVarDecl, len(vs))
	for i, v := range vs {
		out[i] = util.ToVarDecl(v)
	}
	return out
}

// localVarsAsDeclarations declares each variable, typed as the scoped declarations of a Seqn.
func localVarsAsDeclarations(vs []*silver.LocalVar) []silver.Declaration {
	out := make([]silver.Declaration, len(vs))
	for i, v := range vs {
		out[i] = util.ToVarDecl(v)
	}
	return out
}

// localVarsAsAbstract widens []*LocalVar to the []AbstractLocalVar taken by InstantiateVariables.
func localVarsAsAbstract(vs []*silver.LocalVar) []silver.AbstractLocalVar {
	out := make([]silver.AbstractLocalVar, len(vs))
	for i, v := range vs {
		out[i] = v
	}
	return out
}

func localVarsAsExps(vs []*silver.LocalVar) []silver.Exp {
	out := make([]silver.Exp, len(vs))
	for i, v := range vs {
		out[i] = v
	}
	return out
}


// Actual first selected OutlinesImpl demand, independently retained with
// the same LocalVar Ops object needed by subsequent pre/post/modified
// source Sets. No mutation of generatedMembers at this stage.
func(o *OutlinesImpl)ScopedSourceBodyFree(body silver.Stmt)(*scalasilver.SourceOutlineLocalVarCollections,scalachamp.Set[*silver.LocalVar],bool){
    if o==nil{return nil,scalachamp.Set[*silver.LocalVar]{},false}
    domain,known:=scalasilver.NewSourceOutlineLocalVarCollections()
    if !known{return nil,scalachamp.Set[*silver.LocalVar]{},false}
    bodyFree,known:=domain.BodyFree(body)
    if !known{return nil,scalachamp.Set[*silver.LocalVar]{},false}
    return domain,bodyFree,true
}


// Next actual OutlinesImpl preFree demand, sharing the bodyFree key domain;
// no generated member is published and later postFree remains separate.
func(o *OutlinesImpl)ScopedSourcePreFree(domain *scalasilver.SourceOutlineLocalVarCollections,pres []silver.Exp)(scalachamp.Set[*silver.LocalVar],bool){
    if o==nil||domain==nil{return scalachamp.Set[*silver.LocalVar]{},false}
    return domain.FreeFromExpressions(pres)
}


// Actual subsequent postFree and modified demands share the same domain,
// but postFree is a distinct map/fold and modified starts only afterward.
func(o *OutlinesImpl)ScopedSourcePostFree(domain *scalasilver.SourceOutlineLocalVarCollections,posts []silver.Exp)(scalachamp.Set[*silver.LocalVar],bool){
    if o==nil||domain==nil{return scalachamp.Set[*silver.LocalVar]{},false}
    return domain.FreeFromExpressions(posts)
}
func(o *OutlinesImpl)ScopedSourceModified(domain *scalasilver.SourceOutlineLocalVarCollections,body silver.Stmt)(scalachamp.Set[*silver.LocalVar],bool){
    if o==nil||domain==nil{return scalachamp.Set[*silver.LocalVar]{},false}
    return domain.Modified(body)
}


// Actual OutlinesImpl argument/results tuple. The first concat completes
// before the postFree.diff argument, and arguments.toVector completes
// before modified.intersect(bodyFree).toVector. Elements projects the
// retained source iterator order; no JVM Vector reference claim.
func(o *OutlinesImpl)ScopedSourceArgumentsResults(bodyFree,preFree,postFree,modified scalachamp.Set[*silver.LocalVar])([]*silver.LocalVar,[]*silver.LocalVar,bool){
    if o==nil{return nil,nil,false}
    first,_,known:=scalachamp.Concat(bodyFree,preFree)
    if !known{return nil,nil,false}
    postOnly,known:=postFree.Diff(modified)
    if !known{return nil,nil,false}
    argumentsSet,_,known:=scalachamp.Concat(first,postOnly)
    if !known{return nil,nil,false}
    arguments,known:=argumentsSet.Elements()
    if !known{return nil,nil,false}
    resultsSet,known:=modified.Intersect(bodyFree)
    if !known{return nil,nil,false}
    results,known:=resultsSet.Elements()
    if !known{return nil,nil,false}
    return arguments,results,true
}


// The actual generated member RHS prefix retains the source-produced
// formal/return variables and, only on the nontrusted branch, complete
// vectors of prelude and ending assignments. No member list change
// until the real original transformed body and contracts are available.
// Private same-produced-prefix witness: only the actual selected owner
// can publish once, even if a native carrier value is copied.
type sourceOutlinePublication struct{owner *OutlinesImpl;domain *scalasilver.SourceOutlineLocalVarCollections;published bool}
type ScopedSourceOutlineGeneratedPrefix struct{
    publication *sourceOutlinePublication
    arguments,results []*silver.LocalVar
    actualBody rt.Option[*silver.Seqn]
    sourceBody,transformedBody silver.Stmt
    bodyTransformComplete bool
    formals,returns []*silver.LocalVar
    prelude,ending silver.ScopedSourceOutlineStmtVector
    bodySome silver.ScopedSourceOutlineBodySome
    actualPres,actualPosts []silver.Exp
    presComplete,postsComplete bool
    trusted bool
}
func(p ScopedSourceOutlineGeneratedPrefix)NeedsBodyTransform()bool{return !p.trusted}

// Actual source zip yields the complete ordered shortest tuple sequence
// before map constructs assignments. Same source suffix for both
// prelude and ending, with original lhs metadata.
func sourceOutlineAssignmentZip(left,right []*silver.LocalVar)(silver.ScopedSourceOutlineStmtVector,bool){
    type pair struct{l,r *silver.LocalVar}
    zipped:=make([]pair,min(len(left),len(right)))
    for i:=range zipped{zipped[i]=pair{left[i],right[i]}}
    stmts:=make([]silver.Stmt,len(zipped))
    for i,p:=range zipped{
        l,r:=p.l,p.r
        stmts[i]=silver.NewLocalVarAssign(l,r,l.Pos(),l.Info(),l.ErrT())
    }
    return silver.ScopedSourceOutlineMappedStmts(stmts)
}

func(o *OutlinesImpl)ScopedSourcePrepareGeneratedMember(domain *scalasilver.SourceOutlineLocalVarCollections,arguments,results []*silver.LocalVar,trusted bool)(ScopedSourceOutlineGeneratedPrefix,bool){
    if o==nil||domain==nil{return ScopedSourceOutlineGeneratedPrefix{},false}
    // These exact constructor copies read name, original type, then
    // original metadata, with fresh actual LocalVar references.
    formals:=renameLocalVars(arguments,"$in")
    returns:=renameLocalVars(results,"$out")
    prefix:=ScopedSourceOutlineGeneratedPrefix{publication:&sourceOutlinePublication{owner:o,domain:domain},arguments:arguments,results:results,formals:formals,returns:returns,trusted:trusted}
    if !trusted{
        var known bool
        prefix.prelude,known=sourceOutlineAssignmentZip(arguments,formals)
        if !known{return ScopedSourceOutlineGeneratedPrefix{},false}
        // Crucial source order: ending is mapped BEFORE body.transform.
        prefix.ending,known=sourceOutlineAssignmentZip(returns,results)
        if !known{return ScopedSourceOutlineGeneratedPrefix{},false}
    }else{
        prefix.actualBody=rt.None[*silver.Seqn]()
    }
    return prefix,true
}


// Actual nontrusted body.transform demand after original prelude and
// ending. Retain only its completed selected Stmt result. The next
// source sequence concatenation/declaration/Some boundary is separate.
func(o *OutlinesImpl)ScopedSourceBodyTransformPrefix(prefix *ScopedSourceOutlineGeneratedPrefix,body silver.Stmt)bool{
    if o==nil||prefix==nil||prefix.publication==nil||prefix.publication.owner!=o||prefix.publication.published||prefix.trusted||prefix.bodyTransformComplete{return false}
    transformed,known:=scalasilver.SourceOutlineTransformBody(body)
    if !known{return false}
    prefix.sourceBody=body
    prefix.transformedBody=transformed
    prefix.bodyTransformComplete=true
    return true
}

// Original source completes (tb +: ending), then prelude ++ that
// Vector, then arguments.map(ViperUtil.toVarDecl), then body metadata,
// then actual Seqn and fresh Some. Stop on unsupported Vector shape,
// never publish a fabricated member.
func(o *OutlinesImpl)ScopedSourceFinishActualBody(prefix *ScopedSourceOutlineGeneratedPrefix)bool{
    if o==nil||prefix==nil||prefix.publication==nil||prefix.publication.owner!=o||prefix.publication.published||prefix.trusted||!prefix.bodyTransformComplete||prefix.bodySome.Bound(){return false}
    appended,known:=prefix.ending.Prepend(prefix.transformedBody)
    if !known{return false}
    sequence,known:=prefix.prelude.Concat(appended)
    if !known{return false}
    declarations,known:=silver.ScopedSourceOutlineMappedDecls(localVarsAsDeclarations(prefix.arguments))
    if !known{return false}
    seqn,known:=silver.ScopedSourceNewOutlineSeqn(sequence,declarations,prefix.sourceBody.Pos(),prefix.sourceBody.Info(),prefix.sourceBody.ErrT())
    if !known{return false}
    some,known:=silver.ScopedSourceMakeOutlineBodySome(seqn)
    if !known{return false}
    projection,known:=some.Projection()
    if !known{return false}
    prefix.actualBody=projection
    prefix.bodySome=some
    return true
}

// Actual trusted actualPres map; each bounded source LocalVar leaf can
// return and allow the next callback. Unknown strategy stops before
// later callbacks; empty pres has no callback.
func(o *OutlinesImpl)ScopedSourceActualPresPrefix(prefix *ScopedSourceOutlineGeneratedPrefix,pres []silver.Exp)(hasPres,rootBinder,known bool){
    if o==nil||prefix==nil||prefix.publication==nil||prefix.publication.owner!=o||prefix.publication.domain==nil||prefix.publication.published||prefix.presComplete{return false,false,false}
    // Complete source map only for actual admitted local-leaf roots.
    // Unqualified strategy stops before the next expression callback.
    actualPres:=make([]silver.Exp,len(pres))
    for i,exp:=range pres{
        context,known:=prefix.publication.domain.InstantiationPrefix(exp,prefix.arguments,prefix.formals)
        if !known{return true,false,false}
        // The actual selected Let rule now owns its calculateContext
        // and explicit child rewrites; do not repeat the prefix here.
        // Retained source quantifier now owns actual context/child rule.
        // Genuinely unmarked quantifier retains the prior prefix boundary.
        _,let:=exp.(*silver.Let)
        markedQuantifier:=false
        if q,ok:=exp.(silver.QuantifiedExp);ok{
            marked,known:=silver.ScopedSourceQuantifiedProductStatus(q)
            if marked&&!known{return true,true,false}
            markedQuantifier=marked&&known
        }
        if !let&&!markedQuantifier{
            binderPrefix,binder,known:=context.RootBinderPrefix(exp)
            if !known{return true,binder,false}
            if binder{
                _,known=binderPrefix.CompleteContext()
                return true,true,known
            }
        }
        if !scalasilver.SourceOutlineContractRootAdmitted(exp){return true,false,true}
        rewritten,known:=context.RewriteContractRoot(exp)
        if !known{return true,false,false}
        v,ok:=rewritten.(silver.Exp)
        if !ok{return true,false,false}
        actualPres[i]=v
    }
    // Publish only the complete actual source map into the same RHS
    // prefix carrier; its expressions are required by the later Method.
    prefix.actualPres=actualPres
    prefix.presComplete=true
    return false,false,true
}


// Actual original actualPosts callback sequence: selected LabelledOld
// substitutes arguments/formals inside the matching transform rule.
// Retain that actual transformed root before the two subsequent
// independent instantiations (results then arguments). Unknown product
// or substitution is refused at its actual demand.
func(o *OutlinesImpl)ScopedSourceActualPosts(prefix *ScopedSourceOutlineGeneratedPrefix,posts []silver.Exp)bool{
    if o==nil||prefix==nil||prefix.publication==nil||prefix.publication.owner!=o||prefix.publication.domain==nil||prefix.publication.published||!prefix.presComplete||prefix.postsComplete{return false}
    actualPosts:=make([]silver.Exp,len(posts))
    for i,e:=range posts{
        replacedOlds,known:=prefix.publication.domain.TransformPostContract(e,prefix.arguments,prefix.formals)
        if !known{return false}
        replacedResults,known:=prefix.publication.domain.InstantiateContractRoot(replacedOlds,prefix.results,prefix.returns)
        if !known{return false}
        replacedArguments,known:=prefix.publication.domain.InstantiateContractRoot(replacedResults,prefix.arguments,prefix.formals)
        if !known{return false}
        actualPosts[i]=replacedArguments
    }
    prefix.actualPosts=actualPosts
    prefix.postsComplete=true
    return true
}

// This owner boundary is reached only with both complete original
// contract vectors. No generatedMembers update has taken place here.
func(p *ScopedSourceOutlineGeneratedPrefix)ContractsComplete()bool{
    return p!=nil&&p.presComplete&&p.postsComplete
}


// The bounded actual trusted RHS is complete only with original empty
// annotation vector, completed contracts and source None body. It
// constructs the ordinary real Method (not a substitute) and prepends
// it to this owner only after RHS success; then creates the original
// MethodCall with the original unannotated metadata.
func(o *OutlinesImpl)ScopedSourceFinishTrustedEmptyAnnotations(name string,
    annotations []*gobrautil.BackendAnnotation,prefix *ScopedSourceOutlineGeneratedPrefix,
    pos silver.Position,info silver.Info,errT silver.ErrorTrafo)(silver.Stmt,bool){
    if o==nil||prefix==nil||prefix.publication==nil||prefix.publication.owner!=o||
        prefix.publication.published||!prefix.trusted||prefix.actualBody.IsDefined()||!prefix.ContractsComplete(){
        return nil,false
    }
    annotatedInfo,known:=util.ScopedSourceAttachEmptyAnnotations(annotations,info)
    if !known{
        // Actual VprInfo attachment preparation now demands the retained
        // source Map1/ConsInfo on the bounded comment domain. But the
        // selected AnnotationInfo downstream Map/product consumers are
        // still unqualified: do not publish a member with hidden metadata.
        if _,prepared:=util.ScopedSourcePrepareAnnotationInfo(annotations,info);!prepared{return nil,false}
        return nil,false
    }
    formalArgs:=toVarDecls(prefix.formals)
    formalReturns:=toVarDecls(prefix.returns)
    method:=silver.NewMethod(name,formalArgs,formalReturns,prefix.actualPres,prefix.actualPosts,
        prefix.actualBody,pos,annotatedInfo,errT)
    // Original generatedMembers ::= RHS, followed by MethodCall.
    o.generatedMembers=&outlineMemberCons{head:method,tail:o.generatedMembers}
    prefix.publication.published=true
    return silver.NewMethodCall(name,localVarsAsExps(prefix.arguments),prefix.results,pos,info,errT),true
}

// Actual selected nontrusted Method RHS, only after the retained
// constructed body Some and both completed contract maps. Original
// annotation order, formal vectors, eager Method labels traversal,
// publication, then actual MethodCall with original unannotated metadata.
func(o *OutlinesImpl)ScopedSourceFinishNontrustedEmptyAnnotations(name string,
    annotations []*gobrautil.BackendAnnotation,prefix *ScopedSourceOutlineGeneratedPrefix,
    pos silver.Position,info silver.Info,errT silver.ErrorTrafo)(silver.Stmt,bool){
    if o==nil||prefix==nil||prefix.publication==nil||prefix.publication.owner!=o||
        prefix.publication.published||prefix.trusted||!prefix.ContractsComplete(){return nil,false}
    body,present:=prefix.actualBody.Unpack()
    if !present||!prefix.bodySome.BoundTo(body){return nil,false}
    annotatedInfo,known:=util.ScopedSourceAttachEmptyAnnotations(annotations,info)
    if !known{
        if _,prepared:=util.ScopedSourcePrepareAnnotationInfo(annotations,info);!prepared{return nil,false}
        return nil,false
    }
    formalArgs,known:=silver.ScopedSourceOutlineMappedDecls(localVarsAsDeclarations(prefix.formals))
    if !known{return nil,false}
    formalReturns,known:=silver.ScopedSourceOutlineMappedDecls(localVarsAsDeclarations(prefix.returns))
    if !known{return nil,false}
    method,known:=silver.ScopedSourceNewOutlineMethod(name,formalArgs,formalReturns,prefix.actualPres,prefix.actualPosts,
        prefix.bodySome,pos,annotatedInfo,errT)
    if !known{return nil,false}
    o.generatedMembers=&outlineMemberCons{head:method,tail:o.generatedMembers}
    prefix.publication.published=true
    return silver.NewMethodCall(name,localVarsAsExps(prefix.arguments),prefix.results,pos,info,errT),true
}
