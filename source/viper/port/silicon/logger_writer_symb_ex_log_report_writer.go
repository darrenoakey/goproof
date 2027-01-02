// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/writer/SymbExLogReportWriter.scala

package silicon

import (
	"fmt"

	silver "gobra-direct/viper/silver"

	"gobra-direct/viper/rt"
)

// SymbExLogReportWriterT is the wrapper for the SymbExLogReport conversion to JSON.
type SymbExLogReportWriterT struct{ _ byte }

var SymbExLogReportWriter = &SymbExLogReportWriterT{}

func (w *SymbExLogReportWriterT) inverseFunctionsToJSON(invs []*InverseFunctions) any {
	if len(invs) == 0 {
		return jsNull
	}
	out := make([]any, 0)
	for _, inv := range invs {
		for _, a := range inv.DefinitionalAxioms() {
			out = append(out, TermWriter.ToJSON2(a))
		}
	}
	return jsArray(out)
}

func (w *SymbExLogReportWriterT) heapChunkToJSON(chunk Chunk) any {
	switch c := chunk.(type) {
	case *BasicChunk:
		if c.ResourceID() == PredicateID {
			args := make([]any, 0, len(c.Args()))
			for _, a := range c.Args() {
				args = append(args, TermWriter.ToJSON2(a))
			}
			return jsObject{
				"type":      jsString("basic_predicate_chunk"),
				"predicate": jsString(rt.Str(c.Id())),
				"args":      jsArray(args),
				"snap":      TermWriter.ToJSON2(c.Snap()),
				"perm":      TermWriter.ToJSON2(c.Perm()),
				"tag":       jsString(rt.Str(c.Tag())),
			}
		}
		if c.ResourceID() == FieldID && len(c.Args()) == 1 {
			return jsObject{
				"type":     jsString("basic_field_chunk"),
				"field":    jsString(rt.Str(c.Id())),
				"receiver": TermWriter.ToJSON2(c.Args()[0]),
				"snap":     TermWriter.ToJSON2(c.Snap()),
				"perm":     TermWriter.ToJSON2(c.Perm()),
				"tag":      jsString(rt.Str(c.Tag())),
			}
		}
	// TODO: Are ID and bindings needed?
	case *MagicWandChunk:
		args := make([]any, 0, len(c.Args()))
		for _, a := range c.Args() {
			args = append(args, TermWriter.ToJSON2(a))
		}
		return jsObject{
			"type": jsString("basic_magic_wand_chunk"),
			"args": jsArray(args),
			"snap": TermWriter.ToJSON2(c.Snap()),
			"perm": TermWriter.ToJSON2(c.Perm()),
			"tag":  jsString(rt.Str(c.Tag())),
		}
	case *QuantifiedFieldChunk:
		receiver := jsNull
		if r, ok := c.SingletonRcvr().Unpack(); ok {
			receiver = TermWriter.ToJSON2(r)
		}
		hints := jsNull
		if len(c.Hints()) > 0 {
			hs := make([]any, 0, len(c.Hints()))
			for _, h := range c.Hints() {
				hs = append(hs, TermWriter.ToJSON2(h))
			}
			hints = jsArray(hs)
		}
		return jsObject{
			"type":                 jsString("quantified_field_chunk"),
			"field":                jsString(rt.Str(c.Id())),
			"field_value_function": TermWriter.ToJSON2(c.Fvf()),
			"condition":            TermWriter.ToJSON2(c.Condition()),
			"perm":                 TermWriter.ToJSON2(c.PermValue()),
			"invs":                 w.inverseFunctionsToJSON(c.Invs()),
			"receiver":             receiver,
			"tag":                  jsString(rt.Str(c.Tag())),
			"hints":                hints,
		}
	case *QuantifiedPredicateChunk:
		vars := make([]any, 0, len(c.QuantifiedVars()))
		for _, v := range c.QuantifiedVars() {
			vars = append(vars, TermWriter.ToJSON2(v))
		}
		singletonArgs := make([]any, 0)
		if sa, ok := c.SingletonArgs().Unpack(); ok {
			as := make([]any, 0, len(sa))
			for _, a := range sa {
				as = append(as, TermWriter.ToJSON2(a))
			}
			singletonArgs = append(singletonArgs, jsArray(as))
		}
		hints := jsNull
		if len(c.Hints()) > 0 {
			hs := make([]any, 0, len(c.Hints()))
			for _, h := range c.Hints() {
				hs = append(hs, TermWriter.ToJSON2(h))
			}
			hints = jsArray(hs)
		}
		return jsObject{
			"type":                    jsString("quantified_predicate_chunk"),
			"vars":                    jsArray(vars),
			"predicate":               jsString(rt.Str(c.Id())),
			"predicate_snap_function": TermWriter.ToJSON2(c.Psf()),
			"condition":               TermWriter.ToJSON2(c.Condition()),
			"perm":                    TermWriter.ToJSON2(c.PermValue()),
			"invs":                    w.inverseFunctionsToJSON(c.Invs()),
			"singleton_args":          jsArray(singletonArgs),
			"tag":                     jsString(rt.Str(c.Tag())),
			"hints":                   hints,
		}
	case *QuantifiedMagicWandChunk:
		vars := make([]any, 0, len(c.QuantifiedVars()))
		for _, v := range c.QuantifiedVars() {
			vars = append(vars, TermWriter.ToJSON2(v))
		}
		singletonArgs := make([]any, 0)
		if sa, ok := c.SingletonArgs().Unpack(); ok {
			as := make([]any, 0, len(sa))
			for _, a := range sa {
				as = append(as, TermWriter.ToJSON2(a))
			}
			singletonArgs = append(singletonArgs, jsArray(as))
		}
		hints := jsNull
		if len(c.Hints()) > 0 {
			hs := make([]any, 0, len(c.Hints()))
			for _, h := range c.Hints() {
				hs = append(hs, TermWriter.ToJSON2(h))
			}
			hints = jsArray(hs)
		}
		return jsObject{
			"type":               jsString("quantified_magic_wand_chunk"),
			"vars":               jsArray(vars),
			"predicate":          jsString(rt.Str(c.Id())),
			"wand_snap_function": TermWriter.ToJSON2(c.Wsf()),
			"perm":               TermWriter.ToJSON2(c.Perm()),
			"invs":               w.inverseFunctionsToJSON(c.Invs()),
			"singleton_args":     jsArray(singletonArgs),
			"tag":                jsString(rt.Str(c.Tag())),
			"hints":              hints,
		}
	}
	return jsObject{
		"type":  jsString("unstructrured_chunk"),
		"value": jsString(rt.Str(chunk)),
	}
}

// ToJSON translates all members to a JsArray.
//
// members: A symbolic log per member to translate.
// It returns an array of all records.
func (w *SymbExLogReportWriterT) ToJSON(members []*MemberSymbExLog, config *LogConfig) jsArrayValue {
	records := make([]any, 0)
	for _, member := range members {
		records = append(records, w.ToJSON2(member, config)...)
	}
	return jsArray(records)
}

// ToJSON2 translates a MemberSymbExLog to a vector of JsValues.
//
// symbLog: The symbolic log to translate.
// It returns an array of all records.
func (w *SymbExLogReportWriterT) ToJSON2(symbLog *MemberSymbExLog, config *LogConfig) []any {
	allRecords := w.GetAllRecords(symbLog.Log())
	out := make([]any, 0, len(allRecords))
	for _, r := range allRecords {
		out = append(out, w.ToJSON3(r, config))
	}
	return out
}

func (w *SymbExLogReportWriterT) GetAllRecords(logs []SymbolicRecord) []SymbolicRecord {
	out := make([]SymbolicRecord, 0)
	for _, curVal := range logs {
		out = rt.Append(out, w.GetAllRecords2(curVal)...)
	}
	return out
}

func (w *SymbExLogReportWriterT) GetAllRecords2(r SymbolicRecord) []SymbolicRecord {
	// return the record itself plus all records that are referenced by it (which only occurs for branching records)
	if br, ok := r.(*BranchingRecord); ok {
		out := []SymbolicRecord{br}
		for _, branch := range br.GetBranches() {
			out = rt.Append(out, w.GetAllRecords(branch)...)
		}
		return out
	}
	return []SymbolicRecord{r}
}

// ToJSON3 translates a SymbolicRecord to a JsValue.
//
// record: The symbolic to translate.
// It returns the record translated as a JsValue.
func (w *SymbExLogReportWriterT) ToJSON3(record SymbolicRecord, config *LogConfig) any {
	isJoinPoint := false
	isScopeOpen := false
	isScopeClose := false
	isSyntactic := false
	var branches rt.Option[jsArrayValue] = rt.None[jsArrayValue]()
	data := w.ToJSON4(record.GetData(config))
	switch rec := record.(type) {
	case *BranchingRecord:
		bs := make([]any, 0)
		for _, bi := range rec.GetBranchInfos() {
			bs = append(bs, w.ToJSON9(bi))
		}
		branches = rt.Some(jsArray(bs))
	case *JoiningRecord:
		isJoinPoint = true
	case *OpenScopeRecord:
		isScopeOpen = true
	case *CloseScopeRecord:
		isScopeClose = true
	}

	fields := map[string]any{}

	fields["id"] = jsNumber(record.Id())
	fields["kind"] = jsString(record.ToTypeString())
	fields["value"] = jsString(record.ToSimpleString())
	if isJoinPoint {
		fields["isJoinPoint"] = jsBoolean(true)
	}
	if isScopeOpen {
		fields["isScopeOpen"] = jsBoolean(true)
	}
	if isScopeClose {
		fields["isScopeClose"] = jsBoolean(true)
	}
	if isSyntactic {
		fields["isSyntactic"] = jsBoolean(true)
	}
	if jsBranches, ok := branches.Unpack(); ok {
		fields["branches"] = jsBranches
	}
	if jsData, ok := data.Unpack(); ok {
		fields["data"] = jsData
	}

	return jsObject(fields)
}

func (w *SymbExLogReportWriterT) ToJSON4(data *RecordData) rt.Option[jsObject] {
	fields := map[string]any{}

	if refId, ok := data.RefId().Unpack(); ok {
		fields["refId"] = jsNumber(refId)
	}

	if data.IsSmtQuery() {
		fields["isSmtQuery"] = jsBoolean(true)
	}

	if stats, ok := data.SmtStatistics().Unpack(); ok {
		fields["smtStatistics"] = w.ToJSON5(stats)
	}

	if timeMs, ok := data.TimeMs().Unpack(); ok {
		fields["timeMs"] = jsNumberLong(timeMs)
	}

	if pos, ok := data.Pos().Unpack(); ok {
		fields["pos"] = jsString(pos)
	}

	if smtQuery, ok := data.LastSMTQuery().Unpack(); ok {
		fields["lastSMTQuery"] = TermWriter.ToJSON2(smtQuery)
	}

	if store, ok := data.Store().Unpack(); ok {
		fields["store"] = w.ToJSON6(store)
	}

	if heap, ok := data.Heap().Unpack(); ok {
		fields["heap"] = w.ToJSON7(heap)
	}

	if oldHeap, ok := data.OldHeap().Unpack(); ok {
		fields["oldHeap"] = w.ToJSON7(oldHeap)
	}

	if pcs, ok := data.Pcs().Unpack(); ok {
		fields["pcs"] = w.ToJSON8(pcs)
	}

	if len(fields) == 0 {
		return rt.None[jsObject]()
	}
	return rt.Some(jsObject(fields))
}

func (w *SymbExLogReportWriterT) ToJSON5(m rt.Map[string, string]) jsObject {
	fields := map[string]any{}
	for _, kv := range m.Entries() {
		fields[kv.F1] = jsString(kv.F2)
	}
	return jsObject(fields)
}

func (w *SymbExLogReportWriterT) ToJSON6(store Store) jsArrayValue {
	out := make([]any, 0)
	for _, kv := range store.TermValues().Entries() {
		if kv.F1 != nil {
			name := silver.AbstractLocalVarObj.Unapply(kv.F1).Get()
			out = append(out, jsObject{
				"name":  jsString(name),
				"value": TermWriter.ToJSON2(kv.F2),
				"sort":  TermWriter.ToJSON(kv.F2.Sort()),
			})
		} else {
			out = append(out, jsString(fmt.Sprintf("Unexpected variable in store '%s'", rt.Str(kv.F1))))
		}
	}
	return jsArray(out)
}

func (w *SymbExLogReportWriterT) ToJSON7(heap Heap) jsArrayValue {
	out := make([]any, 0)
	for _, ch := range heap.Values() {
		out = append(out, w.heapChunkToJSON(ch))
	}
	return jsArray(out)
}

func (w *SymbExLogReportWriterT) ToJSON8(pcs *InsertionOrderedSet[Term]) jsArrayValue {
	out := make([]any, 0)
	for _, t := range pcs.Iterator() {
		out = append(out, TermWriter.ToJSON2(t))
	}
	return jsArray(out)
}

func (w *SymbExLogReportWriterT) ToJSON9(info *BranchInfo) jsObject {
	records := make([]any, 0, len(info.Records()))
	for _, record := range info.Records() {
		records = append(records, jsNumber(record.Id()))
	}

	return jsObject{
		"isReachable": jsBoolean(info.IsReachable()),
		"startTimeMs": jsNumberLong(info.StartTimeMs()),
		"records":     jsArray(records),
	}
}
