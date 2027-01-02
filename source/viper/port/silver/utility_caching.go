// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/utility/Caching.scala

package silver

import (
	"crypto/md5"
	"slices"
	"sort"
	"unicode/utf16"

	"gobra-direct/viper/rt"
)

// DependencyAware is the trait for classes that collect the dependencies of a method.
//
// Scala: val dependencyHashMap: Map[Method, String] is abstract and is exposed as DependencyHashMap().
// The concrete members are the functions DependencyAware_GetDependencies (public, getDependencies),
// dependencyAware_getDependenciesRec, dependencyAware_markSubAST and dependencyAware_extractOptionalNode.
// Implementing classes provide GetDependencies by delegating to DependencyAware_GetDependencies(self, p, m).
type DependencyAware interface {
	DependencyHashMap() rt.Map[*Method, string]
	GetDependencies(p *Program, m *Method) []Hashable
}

// dependencyAware_getDependenciesRec is the private def getDependenciesRec.
// Get the (irreflexive) transitive closure of dependencies of nodes from a list.
//
// p: The Program under consideration.
// ns: The list of Hashable AST nodes for which the dependencies are collected.
// marker: The set of visited nodes. Needed to avoid infinite recursion and duplicates.
// returns: List of dependency Hashables.
func dependencyAware_getDependenciesRec(self DependencyAware, p *Program, ns []Hashable, marker *rt.MutSet[Hashable]) []Hashable {
	out := []Hashable{}
	for _, n := range ns {
		results := Node_DeepCollect(n.(Node), func(node Node) ([]Hashable, bool) {
			switch x := node.(type) {
			case *FuncApp:
				fn := p.FindFunction(x.Funcname())
				if !marker.Contains(fn) {
					dependencyAware_markSubAST(self, fn, marker)
					deps := []Hashable{fn}
					var next []Hashable
					for _, e := range fn.Pres() {
						next = append(next, e)
					}
					for _, e := range fn.Posts() {
						next = append(next, e)
					}
					next = append(next, dependencyAware_extractOptionalNode(fn.Body())...)
					deps = append(deps, dependencyAware_getDependenciesRec(self, p, next, marker)...)
					return deps, true
				}
				return []Hashable{}, true
			case *PredicateAccess:
				pred := p.FindPredicate(x.PredicateName())
				if !marker.Contains(pred) {
					dependencyAware_markSubAST(self, pred, marker)
					deps := []Hashable{pred}
					deps = append(deps, dependencyAware_getDependenciesRec(self, p, dependencyAware_extractOptionalNode(pred.Body()), marker)...)
					return deps, true
				}
				return []Hashable{}, true
			}
			return nil, false
		})
		for _, r := range results {
			out = append(out, r...)
		}
	}
	return out
}

// dependencyAware_markSubAST is the private def markSubAST: adds every Hashable sub node to the marker.
func dependencyAware_markSubAST(self DependencyAware, node Node, marker *rt.MutSet[Hashable]) {
	Node_DeepCollect(node, func(n Node) (bool, bool) {
		if h, ok := n.(Hashable); ok {
			return marker.Add(h), true
		}
		return false, false
	})
}

// dependencyAware_extractOptionalNode is the private def extractOptionalNode.
func dependencyAware_extractOptionalNode[T any](bla rt.Option[T]) []Hashable {
	if n, ok := bla.Unpack(); ok {
		return []Hashable{rt.As[Hashable](any(n))}
	}
	return nil
}

// DependencyAware_GetDependencies is the method getDependencies.
// Find all (irreflexive) dependencies of the current method.
//
// This method is imprecise, but practical. Here's a list of known imprecisions:
//   - axioms are considered as global dependencies (even if they don't influence the method);
//   - fields are considered as global dependencies (even if they don't influence the method);
//   - concrete predicates used abstractly (w/o unfolding) bring transitive dependencies via their body.
//
// Danger! A bug in this method may lead to unsoundness caused by caching.
//
// p: The Program under consideration.
// m: The Method for which the dependencies should be collected.
// returns: List of dependency Hashables.
func DependencyAware_GetDependencies(self DependencyAware, p *Program, m *Method) []Hashable {
	marker := rt.NewMutSet[Hashable]()
	dependencyAware_markSubAST(self, m, marker)

	out := []Hashable{m}
	for _, d := range p.Domains() {
		out = append(out, d)
	}
	for _, f := range p.Fields() {
		out = append(out, f)
	}

	roots := []Node{}
	for _, e := range m.Pres() {
		roots = append(roots, e)
	}
	for _, e := range m.Posts() {
		roots = append(roots, e)
	}
	if b, ok := m.Body().Unpack(); ok {
		roots = append(roots, b)
	}
	for _, n := range roots {
		results := Node_DeepCollect(n, func(node Node) ([]Hashable, bool) {
			switch x := node.(type) {
			case *MethodCall:
				method := p.FindMethod(x.MethodName())
				if !marker.Contains(method) {
					var deps []Hashable
					for _, a := range method.FormalArgs() {
						deps = append(deps, a)
					}
					for _, a := range method.FormalReturns() {
						deps = append(deps, a)
					}
					for _, a := range method.Pres() {
						deps = append(deps, a)
					}
					for _, a := range method.Posts() {
						deps = append(deps, a)
					}
					args := []Hashable{}
					args = append(args, deps...)
					args = append(args, dependencyAware_getDependenciesRec(self, p, deps, marker)...)
					return args, true
				}
				return []Hashable{}, true
			case *FuncApp:
				return dependencyAware_getDependenciesRec(self, p, []Hashable{x}, marker), true
			case *PredicateAccess:
				return dependencyAware_getDependenciesRec(self, p, []Hashable{x}, marker), true
			}
			return nil, false
		})
		for _, r := range results {
			out = append(out, r...)
		}
	}
	return out
}

// CacheHelperT is the object CacheHelper.
type CacheHelperT struct{ _ byte }

var CacheHelper = &CacheHelperT{}

// BuildHash computes the MD5 digest of s.
// Scala: new String(MessageDigest.getInstance("MD5").digest(s.getBytes)); bytes that are not UTF-8 decode to U+FFFD.
func (*CacheHelperT) BuildHash(s string) string {
	sum := md5.Sum([]byte(s))
	return rt.DecodeUTF8(sum[:])
}

// ComputeEntityHash computes the hash of an AST entity under a prefix.
func (c *CacheHelperT) ComputeEntityHash(prefix string, astNode Node) string {
	// orders subtrees of `astNode` when their ordering does not matter, i.e. a cache entry for a
	// similar node that just has a different ordering of its subtrees should be treated as a cache hit
	var normalizedAstNode Node = astNode
	if n, ok := astNode.(*Domain); ok {
		funcs := append([]*DomainFunc{}, n.Functions()...)
		sort.SliceStable(funcs, func(i, j int) bool {
			return c.DomainFnOrdering(funcs[i], funcs[j]) < 0
		})
		axioms := append([]DomainAxiom{}, n.Axioms()...)
		sort.SliceStable(axioms, func(i, j int) bool {
			return c.DomainAxOrdering(axioms[i], axioms[j]) < 0
		})
		normalizedAstNode = NewDomain(n.Name(), funcs, axioms, n.TypVars(), rt.None[rt.Map[string, string]](), n.Pos(), n.Info(), n.ErrT())
	}
	node := prefix + "_<class " + rt.JavaClassName("viper.silver.ast", astNode) + ">_" + FastPrettyPrinter.Pretty2(normalizedAstNode)
	return c.BuildHash(node)
}

// DomainFnOrdering is the implicit Ordering[DomainFunc]: ordering by the pretty-printed form.
func (*CacheHelperT) DomainFnOrdering(a, b *DomainFunc) int {
	return compareStrings(FastPrettyPrinter.Pretty2(a), FastPrettyPrinter.Pretty2(b))
}

// DomainAxOrdering is the implicit Ordering[DomainAxiom]: ordering by the pretty-printed form.
func (*CacheHelperT) DomainAxOrdering(a, b DomainAxiom) int {
	return compareStrings(FastPrettyPrinter.Pretty2(a), FastPrettyPrinter.Pretty2(b))
}

// compareStrings is the three-way comparison of Scala's String ordering (String.compareTo: by UTF-16 code units).
func compareStrings(a, b string) int {
	return slices.Compare(utf16.Encode([]rune(a)), utf16.Encode([]rune(b)))
}
