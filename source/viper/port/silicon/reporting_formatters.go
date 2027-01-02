// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/reporting/Formatters.scala

package silicon

import (
	"fmt"

	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// TODO: Use a proper pretty-printer such as the one we use for Silver AST nodes and Silicon terms

// StateFormatter formats states, stores, heaps, old heaps and path conditions.
type StateFormatter interface {
	Is_StateFormatter()
	Format(s *State, pcs RecordedPathConditions) string
	Format2(g Store) string
	Format3(h Heap) string
	Format4(oldHeaps rt.Map[string, Heap]) string
	Format5(pcs RecordedPathConditions) string
}

// DefaultStateFormatter is the default StateFormatter.
type DefaultStateFormatter struct{ _ byte; sourceFormatter *DefaultStateFormatter }

// NewDefaultStateFormatter constructs a DefaultStateFormatter.
func NewDefaultStateFormatter() *DefaultStateFormatter { return &DefaultStateFormatter{} }

func (*DefaultStateFormatter) Is_StateFormatter() {}

func (d *DefaultStateFormatter) Format(s *State, pcs RecordedPathConditions) string { d.requireOrdinarySourceFormatter();
	gStr := d.Format2(s.G())
	hStr := d.Format3(s.H())
	oldHeapsStr := d.Format4(s.OldHeaps())

	pcsStr := ""
	if SiliconRunner.Logger().IsTraceEnabled() {
		// TODO: It would be better if the choice between whether or not to include path
		//       conditions in the output were made when instantiating the state formatter
		pcsStr = fmt.Sprintf("%s\n", d.Format5(pcs))
	}

	return fmt.Sprintf("Store: %s,\nHeap: %s,\nOHs: %s,\nPCs: %s)", gStr, hStr, oldHeapsStr, pcsStr)
}

func (d *DefaultStateFormatter) Format2(g Store) string { d.requireOrdinarySourceFormatter();
	// Map.mkString renders each entry as "key -> value"
	return rt.MkString(rt.Map1(g.Values().Entries(), func(e rt.Tuple2[silver.AbstractLocalVar, rt.Tuple2[Term, rt.Option[silver.Exp]]]) string {
		return fmt.Sprintf("%s -> %s", rt.Str(e.F1), rt.Str(e.F2))
	}), "(", ", ", ")")
}

func (d *DefaultStateFormatter) Format3(h Heap) string { d.requireOrdinarySourceFormatter();
	return rt.MkString(h.Values(), "(", ", ", ")")
}

func (d *DefaultStateFormatter) Format4(oldHeaps rt.Map[string, Heap]) string { d.requireOrdinarySourceFormatter();
	return rt.MkString(rt.Map1(oldHeaps.Entries(), func(e rt.Tuple2[string, Heap]) string {
		return fmt.Sprintf("%s: %s", e.F1, d.Format3(e.F2))
	}), "(", ",\n", ")")
}

// Format5 is the path-condition formatter. Attention: The current implementation hides non-null and combine terms!
func (d *DefaultStateFormatter) Format5(pcs RecordedPathConditions) string { d.requireOrdinarySourceFormatter();
	return rt.MkString(rt.FilterNot(pcs.Assumptions().ToSeq(), reportingIsHiddenPathCondition), "(", ", ", ")")
}

// reportingIsHiddenPathCondition is the filterNot predicate of Format5 and toJson3:
// it hides non-null and combine terms.
func reportingIsHiddenPathCondition(c Term) bool {
	if be, ok := c.(*BuiltinEquals); ok {
		if _, isCombine := be.P0().(*Combine); isCombine {
			return true
		}
		if _, isCombine := be.P1().(*Combine); isCombine {
			return true
		}
	}
	if n, ok := c.(*Not); ok {
		if be, ok := n.P().(*BuiltinEquals); ok && be.P1() == NullObj {
			return true
		}
	}
	return false
}

// ToJson is the JSON rendering of a state for the SymbExLogger.
func (d *DefaultStateFormatter) ToJson(s *State, pcs rt.Set[Term]) string { d.requireOrdinarySourceFormatter();
	gStr := d.toJson(s.G())
	hStr := d.toJson2(s.H())
	oldStr := "[]"
	if o, ok := s.OldHeaps().Get(VerifierObj.PRE_STATE_LABEL()).Unpack(); ok {
		oldStr = d.toJson2(o)
	}
	pcsStr := d.toJson3(pcs)
	return fmt.Sprintf(`{"store":%s,"heap":%s,"oldHeap":%s,"pcs":%s}`, gStr, hStr, oldStr, pcsStr)
}

func (d *DefaultStateFormatter) toJson(g Store) string { d.requireOrdinarySourceFormatter();
	values := g.TermValues()
	if values.IsEmpty() {
		return "[]"
	}
	return rt.MkString(rt.Map1(values.Entries(), func(storeChunk rt.Tuple2[silver.AbstractLocalVar, Term]) string {
		return fmt.Sprintf(`{"value":"%s -> %s","type":"%s"}`, rt.Str(storeChunk.F1), rt.Str(storeChunk.F2), rt.Str(storeChunk.F1.Typ()))
	}), "[", ",", "]")
}

func (d *DefaultStateFormatter) toJson2(h Heap) string { d.requireOrdinarySourceFormatter();
	values := h.Values()
	if len(values) == 0 {
		return "[]"
	}
	return rt.MkString(values, "[\"", "\",\"", "\"]")
}

func (d *DefaultStateFormatter) toJson3(pcs rt.Set[Term]) string { d.requireOrdinarySourceFormatter();
	// Attention: Hides non-null and combine terms.
	filteredPcs := rt.FilterNot(pcs.ToSeq(), reportingIsHiddenPathCondition)
	if len(filteredPcs) == 0 {
		return "[]"
	}
	return rt.MkString(filteredPcs, "[\"", "\",\"", "\"]")
}
