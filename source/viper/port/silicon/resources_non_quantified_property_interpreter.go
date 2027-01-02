// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/resources/NonQuantifiedPropertyInterpreter.scala

package silicon

import (
	"fmt"

	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
)

// Info is the case class Info of NonQuantifiedPropertyInterpreter.
type Info struct {
	pm         rt.Map[ChunkPlaceholder, GeneralChunk]
	resourceID ResourceID
 sourcePropertyInfo *sourcePropertyInfoOwner
}

func NewInfo(pm rt.Map[ChunkPlaceholder, GeneralChunk], resourceID ResourceID) *Info {
 sourcePropertyInfoNativeID(resourceID)
	return &Info{pm: pm, resourceID: resourceID}
}

func (x *Info) Pm() rt.Map[ChunkPlaceholder, GeneralChunk] {sourcePropertyInfoNative(x);return x.pm}
func (x *Info) ResourceID() ResourceID {sourcePropertyInfoNative(x);return x.resourceID}
func (x *Info) AddMapping(cp ChunkPlaceholder, ch GeneralChunk) *Info {
 sourcePropertyInfoNative(x);sourcePropertyChunkNative(cp)
	return NewInfo(x.pm.Updated(cp, ch), x.resourceID)
}
func (x *Info) ProductPrefix() string {sourcePropertyInfoNative(x);return "Info"}
func (x *Info) ProductElements() []any {
 sourcePropertyInfoNative(x)
	return []any{x.pm, x.resourceID}
}

// NonQuantifiedPropertyInterpreter is the class NonQuantifiedPropertyInterpreter.
type NonQuantifiedPropertyInterpreter struct {
	PropertyInterpreterBase
	heap                []Chunk
	verifier            Verifier
	nonQuantifiedChunks []GeneralChunk
}

var _ PropertyInterpreter = &NonQuantifiedPropertyInterpreter{}

func NewNonQuantifiedPropertyInterpreter(heap []Chunk, verifier Verifier) *NonQuantifiedPropertyInterpreter {
	x := &NonQuantifiedPropertyInterpreter{}
	x.InitSelf(x)
	x.InitPropertyInterpreter()
	x.heap = heap
	x.verifier = verifier
	// both actual non-quantified chunks and singleton quantified chunks
	// TODO: simplify once singleton quantified chunks are not used anymore
	x.nonQuantifiedChunks = []GeneralChunk{}
	for _, c := range heap {
		switch ch := c.(type) {
		case NonQuantifiedChunk:
			x.nonQuantifiedChunks = rt.Append(x.nonQuantifiedChunks, ch.(GeneralChunk))
		case QuantifiedBasicChunk:
			if ch.SingletonArguments().IsDefined() {
				x.nonQuantifiedChunks = rt.Append(x.nonQuantifiedChunks, ch.(GeneralChunk))
			}
		}
	}
	return x
}

func (*NonQuantifiedPropertyInterpreter) Is_PropertyInterpreter() {}

func (n *NonQuantifiedPropertyInterpreter) NonQuantifiedChunks() []GeneralChunk { n.requireOrdinaryPropertyInterpreter();
	return n.nonQuantifiedChunks
}

/**
 * Builds a term for the path conditions out of the expression. The <code>property</code> my not contain
 * <code>ForEach(...)</code> clauses.
 * @param chunk the chunk used for the <code>This()</code> placeholder
 * @param property a property with an expression potentially containing <code>This()</code>
 * @return the corresponding term
 */
func (n *NonQuantifiedPropertyInterpreter) BuildPathConditionForChunk(chunk NonQuantifiedChunk, property *Property) rt.Tuple2[Term, rt.Option[silver.Exp]] { n.requireOrdinaryPropertyInterpreter();
	info := NewInfo(rt.MapOf(rt.T2[ChunkPlaceholder, GeneralChunk](NewThis(), chunk.(GeneralChunk))), chunk.ResourceID())
	return PropertyInterpreter_BuildPathCondition[Kind](n, property.Expression(), info)
}

// TODO: remove once singleton quantified chunks are not used anymore
func (n *NonQuantifiedPropertyInterpreter) BuildPathConditionForChunk2(chunk QuantifiedBasicChunk, property *Property) rt.Tuple2[Term, rt.Option[silver.Exp]] { n.requireOrdinaryPropertyInterpreter();
	rt.Require(chunk.SingletonArguments().IsDefined(), nil)
	info := NewInfo(rt.MapOf(rt.T2[ChunkPlaceholder, GeneralChunk](NewThis(), chunk.(GeneralChunk))), chunk.ResourceID())
	return PropertyInterpreter_BuildPathCondition[Kind](n, property.Expression(), info)
}

// TODO: remove once singleton quantified chunks are not used anymore
func (n *NonQuantifiedPropertyInterpreter) BuildPathConditionsForChunk(chunk QuantifiedBasicChunk, properties []*Property) []rt.Tuple2[Term, rt.Option[silver.Exp]] { n.requireOrdinaryPropertyInterpreter();
	return rt.Map1(properties, func(p *Property) rt.Tuple2[Term, rt.Option[silver.Exp]] {
		return n.BuildPathConditionForChunk2(chunk, p)
	})
}

/**
 * Builds a term for the path conditions out of the expression. If <code>property</code> contains a
 * <code>ForEach(...)</code> clause, it iterates over each group of chunks with the same chunk ID and ResourceID
 * <code>resourceID</code> separately.
 * @param resourceID a resource ID
 * @param property an expression <b>not</b> containing <code>This()</code>
 * @return the corresponding term
 */
func (n *NonQuantifiedPropertyInterpreter) BuildPathConditionForResource(resourceID ResourceID, property *Property) rt.Tuple2[Term, rt.Option[silver.Exp]] { n.requireOrdinaryPropertyInterpreter();
	return PropertyInterpreter_BuildPathCondition[Kind](n, property.Expression(), NewInfo(rt.EmptyMap[ChunkPlaceholder, GeneralChunk](), resourceID))
}

func (n *NonQuantifiedPropertyInterpreter) BuildPathConditionsForChunk2(chunk NonQuantifiedChunk, properties []*Property) []rt.Tuple2[Term, rt.Option[silver.Exp]] { n.requireOrdinaryPropertyInterpreter();
	return rt.Map1(properties, func(p *Property) rt.Tuple2[Term, rt.Option[silver.Exp]] {
		return n.BuildPathConditionForChunk(chunk, p)
	})
}

func (n *NonQuantifiedPropertyInterpreter) BuildPathConditionsForResource(resourceID ResourceID, properties []*Property) []rt.Tuple2[Term, rt.Option[silver.Exp]] { n.requireOrdinaryPropertyInterpreter();
	return rt.Map1(properties, func(p *Property) rt.Tuple2[Term, rt.Option[silver.Exp]] {
		return n.BuildPathConditionForResource(resourceID, p)
	})
}

func (n *NonQuantifiedPropertyInterpreter) BuildPermissionAccess(chunkPlaceholder ChunkPlaceholder, info any) rt.Tuple2[Term, rt.Option[silver.Exp]] { n.requireOrdinaryPropertyInterpreter();
	in := rt.As[*Info](info)
	ch := in.Pm().Apply(chunkPlaceholder)
	switch c := ch.(type) {
	case NonQuantifiedChunk:
		if n.WithExp() {
			return rt.T2[Term, rt.Option[silver.Exp]](c.Perm(), c.PermExp())
		}
		return rt.T2[Term, rt.Option[silver.Exp]](c.Perm(), rt.None[silver.Exp]())
	// TODO: remove once singleton quantified chunks are not used anymore
	case QuantifiedBasicChunk:
		permTerm := Term_Replace2(c.Perm(), rt.Up[Term](c.(QuantifiedChunk).QuantifiedVars()), rt.Up[Term](c.SingletonArguments().Get()))
		if n.WithExp() {
			qvarExps := c.(QuantifiedChunk).QuantifiedVarExps().Get()
			varNames := rt.Map1(qvarExps, func(d *silver.LocalVarDecl) string { return d.Name() })
			return rt.T2[Term, rt.Option[silver.Exp]](permTerm, rt.Some[silver.Exp](Ast.ReplaceVarsInExp(c.PermExp().Get(), varNames, c.SingletonArgumentExps().Get())))
		}
		return rt.T2[Term, rt.Option[silver.Exp]](permTerm, rt.None[silver.Exp]())
	}
	panic(rt.NewMatchError(ch))
}

func (n *NonQuantifiedPropertyInterpreter) BuildValueAccess(chunkPlaceholder ChunkPlaceholder, info any) rt.Tuple2[Term, rt.Option[silver.Exp]] { n.requireOrdinaryPropertyInterpreter();
	in := rt.As[*Info](info)
	ch := in.Pm().Apply(chunkPlaceholder)
	switch c := ch.(type) {
	case NonQuantifiedChunk:
		if VerifierObj.Config().EnableDebugging().Apply() {
			argsExp := c.ArgsExp()
			return rt.T2[Term, rt.Option[silver.Exp]](c.Snap(), argsExp.Map(func(es []silver.Exp) silver.Exp { return es[0] }))
		}
		return rt.T2[Term, rt.Option[silver.Exp]](c.Snap(), rt.None[silver.Exp]())
	// TODO: remove once singleton quantified chunks are not used anymore
	case QuantifiedBasicChunk:
		if VerifierObj.Config().EnableDebugging().Apply() {
			sa := c.SingletonArguments().Get()
			val := c.(QuantifiedChunk).ValueAt(sa)
			exps := c.SingletonArgumentExps().Get()
			return rt.T2[Term, rt.Option[silver.Exp]](val, rt.Some[silver.Exp](exps[0]))
		}
		return rt.T2[Term, rt.Option[silver.Exp]](c.(QuantifiedChunk).ValueAt(c.SingletonArguments().Get()), rt.None[silver.Exp]())
	}
	panic(rt.NewMatchError(ch))
}

func (n *NonQuantifiedPropertyInterpreter) ExtractArguments(chunkPlaceholder ChunkPlaceholder, info any) rt.Tuple2[[]Term, rt.Option[[]silver.Exp]] { n.requireOrdinaryPropertyInterpreter();
	in := rt.As[*Info](info)
	ch := in.Pm().Apply(chunkPlaceholder)
	switch c := ch.(type) {
	case NonQuantifiedChunk:
		return rt.T2[[]Term, rt.Option[[]silver.Exp]](c.Args(), c.ArgsExp())
	// TODO: remove once singleton quantified chunks are not used anymore
	case QuantifiedBasicChunk:
		singletonArguments := c.SingletonArguments().Get()
		if n.WithExp() {
			return rt.T2[[]Term, rt.Option[[]silver.Exp]](singletonArguments, rt.Some(c.SingletonArgumentExps().Get()))
		}
		return rt.T2[[]Term, rt.Option[[]silver.Exp]](singletonArguments, rt.None[[]silver.Exp]())
	}
	panic(rt.NewMatchError(ch))
}

func (n *NonQuantifiedPropertyInterpreter) BuildCheck(condition PropertyExpression[Boolean], thenDo PropertyExpression[IteUsableKind], otherwise PropertyExpression[IteUsableKind], info any) rt.Tuple2[Term, rt.Option[silver.Exp]] { n.requireOrdinaryPropertyInterpreter();
	conditionTerm := PropertyInterpreter_BuildPathCondition[Kind](n, condition, info).F1
	analysisInfos := n.verifier.Decider().DefaultAnalysisInfos().WithInfo(
		silver.NewStringDependencyAnalysisSourceInfo(fmt.Sprintf("property interpreter: %s", rt.Str(conditionTerm)), silver.NoPosition),
		silver.InternalObj.AsDepType())
	check := n.verifier.Decider().CheckWithNodeId(conditionTerm, VerifierObj.Config().CheckTimeout().Apply(), analysisInfos)
	conditionHolds, checkNodeId := check.F1, check.F2
	if conditionHolds {
		res := PropertyInterpreter_BuildPathCondition[IteUsableKind](n, thenDo, info)
		return rt.T2[Term, rt.Option[silver.Exp]](n.verifier.Decider().AnalysisHooks().WithLabel(res.F1, checkNodeId), res.F2)
	}
	return PropertyInterpreter_BuildPathCondition[IteUsableKind](n, otherwise, info)
}

func (n *NonQuantifiedPropertyInterpreter) BuildForEach(chunkVariables []*ChunkVariable, body PropertyExpression[Boolean], info any) rt.Tuple2[Term, rt.Option[silver.Exp]] { n.requireOrdinaryPropertyInterpreter();
	in := rt.As[*Info](info)
	if _, ok := in.Pm().Lookup(NewThis()); ok {
		panic(rt.NewRuntimeException("Property expressions may not contain any ForEach clauses."))
	} else {
		// when interpreting a static or delayed property, look at every ID separately
		conds := []rt.Tuple2[Term, rt.Option[silver.Exp]]{}
		matching := rt.Filter(n.nonQuantifiedChunks, func(c GeneralChunk) bool { return rt.Equal(c.ResourceID(), in.ResourceID()) })
		for _, chs := range rt.GroupBy(matching, func(ch GeneralChunk) ChunkIdentifer { return ch.Id() }).Values() {
			conds = rt.Append(conds, n.buildForEach(chs, chunkVariables, body, in))
		}
		return rt.T2[Term, rt.Option[silver.Exp]](
			AndObj.Apply(rt.Map1(conds, func(p rt.Tuple2[Term, rt.Option[silver.Exp]]) Term { return p.F1 })...),
			optionWhenExp(n.WithExp(), func() silver.Exp {
				return Ast.BigAnd(rt.Map1(conds, func(p rt.Tuple2[Term, rt.Option[silver.Exp]]) silver.Exp { return p.F2.Get() }))
			}))
	}
}

func (n *NonQuantifiedPropertyInterpreter) buildForEach(chunks []GeneralChunk,
	chunkVariables []*ChunkVariable,
	body PropertyExpression[Boolean],
	info *Info) rt.Tuple2[Term, rt.Option[silver.Exp]] {

	builder := func(chunk GeneralChunk) rt.Tuple2[Term, rt.Option[silver.Exp]] {
		var res rt.Tuple2[Term, rt.Option[silver.Exp]]
		if len(chunkVariables) == 0 {
			panic(rt.NewMatchError(chunkVariables))
		} else if len(chunkVariables) == 1 {
			c := chunkVariables[0]
			res = PropertyInterpreter_BuildPathCondition[Kind](n, body, info.AddMapping(c, chunk))
		} else {
			c := chunkVariables[0]
			tail := chunkVariables[1:]
			res = n.buildForEach(chunks, tail, body, info.AddMapping(c, chunk))
		}
		return rt.T2[Term, rt.Option[silver.Exp]](n.verifier.Decider().AnalysisHooks().WithLabel(res.F1, rt.None[int]()), res.F2)
	}
	conds := []rt.Tuple2[Term, rt.Option[silver.Exp]]{}
	for _, chunk := range chunks {
		// check that only distinct tuples are handled
		// TODO: Is it possible to get this behavior without having to check every tuple?
		exists := false
		for _, mapped := range info.Pm().Values() {
			if rt.Same(chunk, mapped) {
				exists = true
				break
			}
		}
		if !exists {
			res := builder(chunk)
			conds = rt.Append(conds, rt.T2[Term, rt.Option[silver.Exp]](n.verifier.Decider().AnalysisHooks().WithLabel(res.F1, rt.None[int]()), res.F2))
		}
	}
	return rt.T2[Term, rt.Option[silver.Exp]](
		AndObj.Apply(rt.Map1(conds, func(p rt.Tuple2[Term, rt.Option[silver.Exp]]) Term { return p.F1 })...),
		optionWhenExp(n.WithExp(), func() silver.Exp {
			return Ast.BigAnd(rt.Map1(conds, func(p rt.Tuple2[Term, rt.Option[silver.Exp]]) silver.Exp { return p.F2.Get() }))
		}))
}

// optionWhenExp is Option.when(b)(e) for a lazily built expression.
func optionWhenExp(b bool, f func() silver.Exp) rt.Option[silver.Exp] {
	if b {
		return rt.Some(f())
	}
	return rt.None[silver.Exp]()
}
