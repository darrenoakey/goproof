// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/http/jsonWriters/ViperIDEProtocol.scala

package server

import (
	"fmt"
	"maps"
	"slices"
	"strings"

	"gobra-direct/viper/deps/akkahttp"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silicon"
	"gobra-direct/viper/silver"
)

// The spray-json JsValue family is represented by plain Go values, as in the
// Silicon JSON writers and AlloySolutionWriter: a JsObject is a map[string]any,
// a JsArray is a non-nil slice, JsNull is nil, and JsString, JsNumber and
// JsBoolean are the corresponding Go values. JsObject(members: _*) of spray-json
// 1.3.6 builds a TreeMap, so its fields are printed in the order of their names. Only
// JsObject(map) keeps the iteration order of the Map; it is an akkahttp.JsMapObject.

// RootJsonFormat is spray.json.RootJsonFormat[T]. ToJson yields the JsValue for
// nesting; Write and Read are the forms consumed by HTTP marshalling.
type RootJsonFormat[T any] struct {
	RequestRootJSONFormat[T]
	toJson func(T) any
}

// ToJson is obj.toJson with this format.
func (f RootJsonFormat[T]) ToJson(obj T) any { return f.toJson(obj) }

// newRootJsonFormat combines the two directions; writing uses the CompactPrinter.
func newRootJsonFormat[T any](read func([]byte) (T, error), write func(T) any) RootJsonFormat[T] {
	return RootJsonFormat[T]{
		RequestRootJSONFormat: RequestRootJSONFormat[T]{
			read: read,
			write: func(obj T) ([]byte, error) {
				return []byte(akkahttp.CompactPrint(write(obj))), nil
			},
		},
		toJson: write,
	}
}

// liftJsonWriter is spray.json's lift(writer): the resulting format cannot read.
func liftJsonWriter[T any](write func(T) any) RootJsonFormat[T] {
	return newRootJsonFormat(func([]byte) (T, error) {
		var zero T
		return zero, fmt.Errorf("JsonReader implementation missing")
	}, write)
}

// jsonFormat1 is spray.json's jsonFormat1 for a case class with a single String field.
func jsonFormat1[T any](field string, construct func(string) T, get func(T) string) RootJsonFormat[T] {
	return newRootJsonFormat(func(b []byte) (T, error) {
		values, err := readRequestStrings(b, field)
		if err != nil {
			var zero T
			return zero, err
		}
		return construct(values[0]), nil
	}, func(obj T) any {
		return map[string]any{field: get(obj)}
	})
}

// jsonArray is JsArray(xs.map(_.toJson).toVector).
func jsonArray[T any](xs []T, toJson func(T) any) []any {
	values := make([]any, len(xs))
	for i, x := range xs {
		values[i] = toJson(x)
	}
	return values
}

// jsMapObject is JsObject(m.map { case (k, v) => (k, toJson(v)) }).
func jsMapObject[V any](m rt.Map[string, V], toJson func(V) any) any {
	return akkahttp.NewJsMapObject(rt.Map1(m.Entries(), func(entry rt.Tuple2[string, V]) rt.Tuple2[string, any] {
		return rt.T2(entry.F1, toJson(entry.F2))
	}))
}

// jsLogObject restores JsObject(fields) for a Map that SymbExLogReportWriter has built by adding
// the given names in this order, since its translation returns a Go map.
func jsLogObject(object map[string]any, names ...string) any {
	fields := make([]rt.Tuple2[string, any], 0, len(object))
	for _, name := range names {
		if value, ok := object[name]; ok {
			fields = append(fields, rt.T2(name, value))
		}
	}
	return akkahttp.NewJsMapObject(fields)
}

// jsLogRecord restores the order of the fields in a record of SymbExLogReportWriter.ToJSON.
func jsLogRecord(value any) any {
	record := maps.Clone(value.(map[string]any))
	if data, ok := record["data"].(map[string]any); ok {
		data = maps.Clone(data)
		if statistics, ok := data["smtStatistics"].(map[string]any); ok {
			data["smtStatistics"] = jsLogObject(statistics, slices.Sorted(maps.Keys(statistics))...)
		}
		record["data"] = jsLogObject(data, "refId", "isSmtQuery", "smtStatistics", "timeMs", "pos",
			"lastSMTQuery", "store", "heap", "oldHeap", "pcs")
	}
	return jsLogObject(record, "id", "kind", "value", "isJoinPoint", "isScopeOpen", "isScopeClose",
		"isSyntactic", "branches", "data")
}

// ViperIDEProtocolT is the object ViperIDEProtocol.
type ViperIDEProtocolT struct{ _ byte }

var ViperIDEProtocol = &ViperIDEProtocolT{}

type VerificationRequestAccept struct {
	ast_id *AstJobId
	ver_id *VerJobId
}

func NewVerificationRequestAccept(ast_id *AstJobId, ver_id *VerJobId) *VerificationRequestAccept {
	return &VerificationRequestAccept{ast_id: ast_id, ver_id: ver_id}
}
func (r *VerificationRequestAccept) Ast_id() *AstJobId      { return r.ast_id }
func (r *VerificationRequestAccept) Ver_id() *VerJobId      { return r.ver_id }
func (*VerificationRequestAccept) ProductPrefix() string    { return "VerificationRequestAccept" }
func (r *VerificationRequestAccept) ProductElements() []any { return []any{r.ast_id, r.ver_id} }

type VerificationRequestReject struct{ msg string }

func NewVerificationRequestReject(msg string) *VerificationRequestReject { return &VerificationRequestReject{msg: msg} }
func (r *VerificationRequestReject) Msg() string { return r.msg }
func (*VerificationRequestReject) ProductPrefix() string { return "VerificationRequestReject" }
func (r *VerificationRequestReject) ProductElements() []any { return []any{r.msg} }

type ServerStopConfirmed struct{ msg string }

func NewServerStopConfirmed(msg string) *ServerStopConfirmed { return &ServerStopConfirmed{msg: msg} }
func (r *ServerStopConfirmed) Msg() string { return r.msg }
func (*ServerStopConfirmed) ProductPrefix() string { return "ServerStopConfirmed" }
func (r *ServerStopConfirmed) ProductElements() []any { return []any{r.msg} }

type JobDiscardAccept struct{ msg string }

func NewJobDiscardAccept(msg string) *JobDiscardAccept { return &JobDiscardAccept{msg: msg} }
func (r *JobDiscardAccept) Msg() string { return r.msg }
func (*JobDiscardAccept) ProductPrefix() string { return "JobDiscardAccept" }
func (r *JobDiscardAccept) ProductElements() []any { return []any{r.msg} }

type JobDiscardReject struct{ msg string }

func NewJobDiscardReject(msg string) *JobDiscardReject { return &JobDiscardReject{msg: msg} }
func (r *JobDiscardReject) Msg() string { return r.msg }
func (*JobDiscardReject) ProductPrefix() string { return "JobDiscardReject" }
func (r *JobDiscardReject) ProductElements() []any { return []any{r.msg} }

type CacheFlushAccept struct{ msg string }

func NewCacheFlushAccept(msg string) *CacheFlushAccept { return &CacheFlushAccept{msg: msg} }
func (r *CacheFlushAccept) Msg() string { return r.msg }
func (*CacheFlushAccept) ProductPrefix() string { return "CacheFlushAccept" }
func (r *CacheFlushAccept) ProductElements() []any { return []any{r.msg} }

type CacheFlushReject struct{ msg string }

func NewCacheFlushReject(msg string) *CacheFlushReject { return &CacheFlushReject{msg: msg} }
func (r *CacheFlushReject) Msg() string { return r.msg }
func (*CacheFlushReject) ProductPrefix() string { return "CacheFlushReject" }
func (r *CacheFlushReject) ProductElements() []any { return []any{r.msg} }

type AlloyGenerationRequestReject struct{ reason string }

func NewAlloyGenerationRequestReject(reason string) *AlloyGenerationRequestReject { return &AlloyGenerationRequestReject{reason: reason} }
func (r *AlloyGenerationRequestReject) Reason() string { return r.reason }
func (*AlloyGenerationRequestReject) ProductPrefix() string { return "AlloyGenerationRequestReject" }
func (r *AlloyGenerationRequestReject) ProductElements() []any { return []any{r.reason} }

type AlloyGenerationRequestComplete struct{ solution A4Solution }

func NewAlloyGenerationRequestComplete(solution A4Solution) *AlloyGenerationRequestComplete {
	return &AlloyGenerationRequestComplete{solution: solution}
}
func (r *AlloyGenerationRequestComplete) Solution() A4Solution { return r.solution }
func (*AlloyGenerationRequestComplete) ProductPrefix() string {
	return "AlloyGenerationRequestComplete"
}
func (r *AlloyGenerationRequestComplete) ProductElements() []any { return []any{r.solution} }

func (*ViperIDEProtocolT) VerReqAccept_writer() RootJsonFormat[*VerificationRequestAccept] {
	return liftJsonWriter(func(obj *VerificationRequestAccept) any {
		return map[string]any{
			"ast_id": obj.Ast_id().Id(),
			"id":     obj.Ver_id().Id(),
		}
	})
}

func (*ViperIDEProtocolT) VerReqReject_format() RootJsonFormat[*VerificationRequestReject] {
	return jsonFormat1("msg", NewVerificationRequestReject, (*VerificationRequestReject).Msg)
}

func (*ViperIDEProtocolT) ServerStopConfirmed_format() RootJsonFormat[*ServerStopConfirmed] {
	return jsonFormat1("msg", NewServerStopConfirmed, (*ServerStopConfirmed).Msg)
}

func (*ViperIDEProtocolT) JobDiscardAccept_format() RootJsonFormat[*JobDiscardAccept] {
	return jsonFormat1("msg", NewJobDiscardAccept, (*JobDiscardAccept).Msg)
}

func (*ViperIDEProtocolT) JobDiscardReject_format() RootJsonFormat[*JobDiscardReject] {
	return jsonFormat1("msg", NewJobDiscardReject, (*JobDiscardReject).Msg)
}

func (*ViperIDEProtocolT) CacheFlushAccept_format() RootJsonFormat[*CacheFlushAccept] {
	return jsonFormat1("msg", NewCacheFlushAccept, (*CacheFlushAccept).Msg)
}

func (*ViperIDEProtocolT) CacheFlushReject_format() RootJsonFormat[*CacheFlushReject] {
	return jsonFormat1("msg", NewCacheFlushReject, (*CacheFlushReject).Msg)
}

func (*ViperIDEProtocolT) AlloyGenReqReject_format() RootJsonFormat[*AlloyGenerationRequestReject] {
	return jsonFormat1("reason", NewAlloyGenerationRequestReject, (*AlloyGenerationRequestReject).Reason)
}

func (*ViperIDEProtocolT) AlloyGenReqComplete_format() RootJsonFormat[*AlloyGenerationRequestComplete] {
	return liftJsonWriter(func(obj *AlloyGenerationRequestComplete) any {
		return AlloySolutionWriter.ToJSON(obj.Solution())
	})
}

// Implicit conversions for reporter.Message.

func (*ViperIDEProtocolT) File_format() RootJsonFormat[silver.File] {
	return liftJsonWriter(func(obj silver.File) any {
		return obj.ToAbsolutePath().String()
	})
}

func (v *ViperIDEProtocolT) SourcePosition_writer() RootJsonFormat[silver.AbstractSourcePosition] {
	return liftJsonWriter(func(obj silver.AbstractSourcePosition) any {
		var file any
		if obj.File() != nil {
			//FIXME This hack is needed due to the following bug in Silver: https://github.com/viperproject/silver/issues/253
			//TODO  The bug has been fixed. Review if this is still needed.
			file = v.File_format().ToJson(obj.File())
		} else {
			file = "<undefined>"
		}
		var end any
		if end_pos, ok := obj.End().Unpack(); ok {
			end = fmt.Sprintf("%d:%d", end_pos.Line(), end_pos.Column())
		} else {
			end = "<undefined>"
		}
		return map[string]any{
			"file":  file,
			"start": fmt.Sprintf("%d:%d", obj.Line(), obj.Column()),
			"end":   end,
		}
	})
}

func (v *ViperIDEProtocolT) Position_writer() RootJsonFormat[silver.Position] {
	return liftJsonWriter(func(obj silver.Position) any {
		switch p := obj.(type) {
		case *silver.NoPositionT:
			return p.String()
		case silver.AbstractSourcePosition:
			return v.SourcePosition_writer().ToJson(p)
		case silver.HasLineColumn:
			return fmt.Sprintf("%d:%d", p.Line(), p.Column())
		case *silver.VirtualPosition:
			return p.String()
		default:
			panic(rt.NewMatchError(obj))
		}
	})
}

func (*ViperIDEProtocolT) OptionAny_writer() RootJsonFormat[rt.Option[any]] {
	return liftJsonWriter(func(obj rt.Option[any]) any {
		if stuff, ok := obj.Unpack(); ok {
			return rt.Str(stuff)
		}
		return map[string]any{}
	})
}

func (v *ViperIDEProtocolT) Entity_writer() RootJsonFormat[silver.Entity] {
	return liftJsonWriter(func(obj silver.Entity) any {
		var entity_type string
		switch any(obj).(type) {
		case *silver.Method:
			entity_type = "method"
		case *silver.Function:
			entity_type = "function"
		case *silver.Predicate:
			entity_type = "predicate"
		case *silver.Domain:
			entity_type = "domain"
		case *silver.Field:
			entity_type = "field"
		default:
			entity_type = fmt.Sprintf("<not a Viper top-lever entity: %s>", strings.ReplaceAll(nodeClassName(obj), "$", ".")) // getCanonicalName
		}
		return map[string]any{
			"type":     entity_type,
			"name":     obj.Name(),
			"position": v.Position_writer().ToJson(obj.Pos()),
		}
	})
}

func (*ViperIDEProtocolT) ConstantEntry_writer() RootJsonFormat[*silver.ConstantEntry] {
	return liftJsonWriter(func(obj *silver.ConstantEntry) any { return obj.Value() })
}

func (v *ViperIDEProtocolT) ApplicationEntry_writer() RootJsonFormat[*silver.ApplicationEntry] {
	return liftJsonWriter(func(obj *silver.ApplicationEntry) any {
		return map[string]any{
			"name": obj.Name(),
			"args": jsonArray(obj.Arguments(), v.ModelValue_writer().ToJson),
		}
	})
}

func (v *ViperIDEProtocolT) ModelValue_writer() RootJsonFormat[silver.ValueEntry] {
	return liftJsonWriter(func(obj silver.ValueEntry) any {
		switch e := obj.(type) {
		case *silver.ConstantEntry:
			return map[string]any{
				"type":  "constant_entry",
				"value": v.ConstantEntry_writer().ToJson(e),
			}
		case *silver.ApplicationEntry:
			return map[string]any{
				"type":  "application_entry",
				"value": v.ApplicationEntry_writer().ToJson(e),
			}
		case *silver.UnspecifiedEntryT:
			return map[string]any{
				"type":  "unspecified_entry",
				"value": silver.UnspecifiedEntry.String(),
			}
		default:
			panic(rt.NewMatchError(obj))
		}
	})
}

func (v *ViperIDEProtocolT) MapEntry_writer() RootJsonFormat[*silver.MapEntry] {
	return liftJsonWriter(func(obj *silver.MapEntry) any {
		return map[string]any{
			"type": "map_entry",
			"cases": jsonArray(obj.Options().Entries(), func(option rt.Tuple2[[]silver.ValueEntry, silver.ValueEntry]) any {
				args, res := option.F1, option.F2
				return map[string]any{
					"args":  jsonArray(args, v.ModelValue_writer().ToJson),
					"value": v.ModelValue_writer().ToJson(res),
				}
			}),
			"default": v.ModelValue_writer().ToJson(obj.Default()),
		}
	})
}

func (v *ViperIDEProtocolT) ModelEntry_writer() RootJsonFormat[silver.ModelEntry] {
	return liftJsonWriter(func(obj silver.ModelEntry) any {
		switch e := obj.(type) {
		case silver.ValueEntry:
			return v.ModelValue_writer().ToJson(e)
		case *silver.MapEntry:
			return v.MapEntry_writer().ToJson(e)
		default:
			panic(rt.NewMatchError(obj))
		}
	})
}

func (v *ViperIDEProtocolT) Model_writer() RootJsonFormat[*silver.Model] {
	return liftJsonWriter(func(obj *silver.Model) any {
		return jsMapObject(obj.Entries(), v.ModelEntry_writer().ToJson)
	})
}

func (v *ViperIDEProtocolT) Counterexample_writer() RootJsonFormat[silver.Counterexample] {
	return liftJsonWriter(func(obj silver.Counterexample) any {
		return map[string]any{"model": v.Model_writer().ToJson(obj.Model())}
	})
}

func (v *ViperIDEProtocolT) AbstractError_writer() RootJsonFormat[silver.AbstractError] {
	return liftJsonWriter(func(obj silver.AbstractError) any {
		switch e := obj.(type) {
		case silver.VerificationError:
			counterexamples := rt.FlatMap(e.FailureContexts(), func(ctx silver.FailureContext) []silver.Counterexample {
				return ctx.CounterExample().ToSeq()
			})
			return map[string]any{
				"tag":             obj.FullId(),
				"text":            obj.ReadableMessage(),
				"position":        v.Position_writer().ToJson(obj.Pos()),
				"cached":          obj.Cached(),
				"counterexamples": jsonArray(counterexamples, v.Counterexample_writer().ToJson),
			}
		default:
			return map[string]any{
				"tag":      obj.FullId(),
				"text":     obj.ReadableMessage(),
				"position": v.Position_writer().ToJson(obj.Pos()),
				"cached":   obj.Cached(),
			}
		}
	})
}

func (v *ViperIDEProtocolT) Failure_writer() RootJsonFormat[*silver.Failure] {
	return liftJsonWriter(func(obj *silver.Failure) any {
		return map[string]any{
			"type":   "error",
			"errors": jsonArray(obj.Errors(), v.AbstractError_writer().ToJson),
		}
	})
}

func (v *ViperIDEProtocolT) EntitySuccessMessage_writer() RootJsonFormat[*silver.EntitySuccessMessage] {
	return liftJsonWriter(func(obj *silver.EntitySuccessMessage) any {
		return map[string]any{
			"entity": v.Entity_writer().ToJson(obj.Concerning()),
			"time":   obj.VerificationTime(),
			"cached": obj.Cached(),
		}
	})
}

func (v *ViperIDEProtocolT) EntityFailureMessage_writer() RootJsonFormat[*silver.EntityFailureMessage] {
	return liftJsonWriter(func(obj *silver.EntityFailureMessage) any {
		return map[string]any{
			"entity": v.Entity_writer().ToJson(obj.Concerning()),
			"time":   obj.VerificationTime(),
			"result": v.Failure_writer().ToJson(obj.Result().(*silver.Failure)),
			"cached": obj.Cached(),
		}
	})
}

func (v *ViperIDEProtocolT) BranchFailureMessage_writer() RootJsonFormat[*silver.BranchFailureMessage] {
	return liftJsonWriter(func(obj *silver.BranchFailureMessage) any {
		return map[string]any{
			"entity": v.Entity_writer().ToJson(obj.Concerning()),
			"result": v.Failure_writer().ToJson(obj.Result().(*silver.Failure)),
			"cached": obj.Cached(),
		}
	})
}

// CachedEntityMessage_writer: `CachedEntityMessage` is not sealed, so backends may provide their own
// implementations for which only the fields of `VerificationResultMessage` are known.
func (v *ViperIDEProtocolT) CachedEntityMessage_writer() RootJsonFormat[silver.CachedEntityMessage] {
	return liftJsonWriter(func(obj silver.CachedEntityMessage) any {
		return map[string]any{"result": v.VerificationResult_writer().ToJson(obj.Result())}
	})
}

func (v *ViperIDEProtocolT) AstConstructionMessage_writer() RootJsonFormat[silver.AstConstructionResultMessage] {
	return liftJsonWriter(func(obj silver.AstConstructionResultMessage) any {
		var status, details any
		switch obj.(type) {
		case *silver.AstConstructionSuccessMessage:
			status = "success"
		case *silver.AstConstructionFailureMessage:
			status = "failure"
		default:
			panic(rt.NewMatchError(obj))
		}
		switch m := obj.(type) {
		case *silver.AstConstructionSuccessMessage:
			details = v.AstConstructionSuccess_writer().ToJson(m)
		case *silver.AstConstructionFailureMessage:
			details = v.AstConstructionFailure_writer().ToJson(m)
		default:
			panic(rt.NewMatchError(obj))
		}
		return map[string]any{"status": status, "details": details}
	})
}

func (*ViperIDEProtocolT) AstConstructionSuccess_writer() RootJsonFormat[*silver.AstConstructionSuccessMessage] {
	return liftJsonWriter(func(obj *silver.AstConstructionSuccessMessage) any {
		return map[string]any{"time": obj.AstConstructionTime()}
	})
}

func (v *ViperIDEProtocolT) AstConstructionFailure_writer() RootJsonFormat[*silver.AstConstructionFailureMessage] {
	return liftJsonWriter(func(obj *silver.AstConstructionFailureMessage) any {
		return map[string]any{
			"time":   obj.AstConstructionTime(),
			"result": v.Failure_writer().ToJson(obj.Result()),
		}
	})
}

func (*ViperIDEProtocolT) OverallSuccessMessage_writer() RootJsonFormat[*silver.OverallSuccessMessage] {
	return liftJsonWriter(func(obj *silver.OverallSuccessMessage) any {
		return map[string]any{"time": obj.VerificationTime()}
	})
}

func (v *ViperIDEProtocolT) OverallFailureMessage_writer() RootJsonFormat[*silver.OverallFailureMessage] {
	return liftJsonWriter(func(obj *silver.OverallFailureMessage) any {
		return map[string]any{
			"time":   obj.VerificationTime(),
			"result": v.Failure_writer().ToJson(obj.Result().(*silver.Failure)),
		}
	})
}

func (v *ViperIDEProtocolT) VerificationResult_writer() RootJsonFormat[silver.VerificationResult] {
	return liftJsonWriter(func(obj silver.VerificationResult) any {
		switch f := obj.(type) {
		case *silver.SuccessT:
			return map[string]any{"type": "success"}
		case *silver.Failure:
			return v.Failure_writer().ToJson(f)
		default:
			panic(rt.NewMatchError(obj))
		}
	})
}

func (v *ViperIDEProtocolT) VerifResultMessage_writer() RootJsonFormat[silver.VerificationResultMessage] {
	return liftJsonWriter(func(obj silver.VerificationResultMessage) any {
		var is_overall bool
		switch obj.(type) {
		case *silver.OverallFailureMessage:
			is_overall = true
		case *silver.OverallSuccessMessage:
			is_overall = true
		default:
			is_overall = false
		}
		var status, kind, details any
		switch obj.Result().(type) {
		case *silver.SuccessT:
			status = "success"
		default:
			status = "failure"
		}
		if is_overall {
			kind = "overall"
		} else {
			kind = "for_entity"
		}
		switch m := obj.(type) {
		case *silver.OverallFailureMessage:
			details = v.OverallFailureMessage_writer().ToJson(m)
		case *silver.OverallSuccessMessage:
			details = v.OverallSuccessMessage_writer().ToJson(m)
		case *silver.EntityFailureMessage:
			details = v.EntityFailureMessage_writer().ToJson(m)
		case *silver.EntitySuccessMessage:
			details = v.EntitySuccessMessage_writer().ToJson(m)
		case *silver.BranchFailureMessage:
			details = v.BranchFailureMessage_writer().ToJson(m)
		case silver.CachedEntityMessage:
			details = v.CachedEntityMessage_writer().ToJson(m)
		default:
			panic(rt.NewMatchError(obj))
		}
		return map[string]any{
			"verifier": obj.Verifier(),
			"status":   status,
			"kind":     kind,
			"details":  details,
		}
	})
}

func (*ViperIDEProtocolT) StatisticsReport_writer() RootJsonFormat[*silver.StatisticsReport] {
	return liftJsonWriter(func(obj *silver.StatisticsReport) any {
		return map[string]any{
			"methods":    obj.NOfMethods(),
			"functions":  obj.NOfFunctions(),
			"predicates": obj.NOfPredicates(),
			"domains":    obj.NOfDomains(),
			"fields":     obj.NOfFields(),
		}
	})
}

func (v *ViperIDEProtocolT) ProgramOutlineReport_writer() RootJsonFormat[*silver.ProgramOutlineReport] {
	return liftJsonWriter(func(obj *silver.ProgramOutlineReport) any {
		return map[string]any{"members": jsonArray(obj.Members(), v.Entity_writer().ToJson)}
	})
}

func (*ViperIDEProtocolT) ViperAtomicType_writer() RootJsonFormat[silver.AtomicType] {
	return liftJsonWriter(func(obj silver.AtomicType) any {
		switch t := any(obj).(type) {
		case *silver.IntT:
			return "Int"
		case *silver.BoolT:
			return "Bool"
		case *silver.PermT:
			return "Perm"
		case *silver.RefT:
			return "Ref"
		case *silver.InternalTypeObjT:
			return "Internal"
		case *silver.WandT:
			return "Wand"
		case *silver.BackendType:
			return map[string]any{
				"viperName":       t.ViperName(),
				"interpretations": jsMapObject(t.Interpretations(), func(s string) any { return s }),
			}
		default:
			panic(rt.NewMatchError(obj))
		}
	})
}

func (v *ViperIDEProtocolT) ViperGenericType_writer() RootJsonFormat[silver.GenericType] {
	return liftJsonWriter(func(obj silver.GenericType) any {
		if obj.IsConcrete() {
			// If this is a concrete type instantiation, we serialize it concretely
			switch t := obj.(type) {
			case silver.CollectionType:
				return map[string]any{
					"collection": t.GenericName(),
					"elements":   v.ViperType_writer().ToJson(t.ElementType()),
				}
			case *silver.MapType:
				return map[string]any{
					"collection": "Map",
					"keys":       v.ViperType_writer().ToJson(t.KeyType()),
					"values":     v.ViperType_writer().ToJson(t.ValueType()),
				}
			case *silver.DomainType:
				return map[string]any{
					"collection": t.DomainName(),
					"typeParams": jsonArray(t.PartialTypVarsMap().Values(), v.ViperType_writer().ToJson),
				}
			default:
				panic(rt.NewMatchError(obj))
			}
		} else {
			// If this is not a concrete type instantiation, we serialize it generically
			return obj.GenericName()
		}
	})
}

func (v *ViperIDEProtocolT) ViperType_writer() RootJsonFormat[silver.ViperType] {
	return liftJsonWriter(func(obj silver.ViperType) any {
		switch t := obj.(type) {
		case silver.AtomicType:
			return map[string]any{"kind": "atomic", "typename": v.ViperAtomicType_writer().ToJson(t)}
		case silver.GenericType:
			return map[string]any{
				"kind":       "generic",
				"typename":   v.ViperGenericType_writer().ToJson(t),
				"isConcrete": t.IsConcrete(),
			}
		case silver.ExtensionType:
			return map[string]any{"kind": "extension", "typename": rt.Str(t)}
		default:
			/** TODO: check why trait [[viper.silver.ast.Type]] is not sealed */
			return map[string]any{"kind": "weird_type", "typename": rt.Str(t)}
		}
	})
}

func (v *ViperIDEProtocolT) SymbolType_writer() RootJsonFormat[silver.SymbolKind] {
	return liftJsonWriter(func(obj silver.SymbolKind) any {
		switch symbol := obj.(type) {
		case silver.TypedSymbol:
			return map[string]any{
				"name":      symbol.Name(),
				"viperType": v.ViperType_writer().ToJson(symbol.ViperType()),
			}
		default:
			return map[string]any{"name": symbol.Name()}
		}
	})
}

// Definition_writer is a legacy marshaller format. Using three different position types in one case class is
// ugly, but a valid workaround for handling all cases of AST construction. If you want to try to
// improve/refactor, see [[viper.server.utility.ProgramDefinitionsProvider]] for the usage Definition.
func (v *ViperIDEProtocolT) Definition_writer() RootJsonFormat[*silver.Definition] {
	return liftJsonWriter(func(obj *silver.Definition) any {
		var scopeStart, scopeEnd any
		if s, ok := obj.Scope().Unpack(); ok {
			scopeStart = fmt.Sprintf("%d:%d", s.Start().Line(), s.Start().Column())
		} else {
			scopeStart = "global"
		}
		if s, ok := obj.Scope().Unpack(); ok && s.End().IsDefined() {
			scopeEnd = fmt.Sprintf("%d:%d", s.End().Get().Line(), s.End().Get().Column())
		} else {
			scopeEnd = "global"
		}
		return map[string]any{
			"name":       obj.Name(),
			"type":       v.SymbolType_writer().ToJson(obj.Typ()),
			"location":   v.Position_writer().ToJson(obj.Location()),
			"scopeStart": scopeStart,
			"scopeEnd":   scopeEnd,
		}
	})
}

func (v *ViperIDEProtocolT) ProgramDefinitionsReport_writer() RootJsonFormat[*silver.ProgramDefinitionsReport] {
	return liftJsonWriter(func(obj *silver.ProgramDefinitionsReport) any {
		return map[string]any{"definitions": jsonArray(obj.Definitions(), v.Definition_writer().ToJson)}
	})
}

func (*ViperIDEProtocolT) SymbExLogReport_writer() RootJsonFormat[*silver.ExecutionTraceReport] {
	return liftJsonWriter(func(obj *silver.ExecutionTraceReport) any {
		members := rt.Map1(obj.MemberTraces(), rt.As[*silicon.MemberSymbExLog])
		termToJSON := func(term any) any { return silicon.TermWriter.ToJSON2(rt.As[silicon.Term](term)) }
		macros := make([]any, 0)
		for _, m := range members {
			for _, macro := range m.Macros().Entries() {
				macros = append(macros, map[string]any{
					"macro": silicon.TermWriter.ToJSON2(macro.F1),
					"body":  silicon.TermWriter.ToJSON2(macro.F2),
				})
			}
		}
		return map[string]any{
			"members":            jsonArray(silicon.SymbExLogReportWriter.ToJSON(members, silicon.LogConfigObj.Default()), jsLogRecord),
			"axioms":             jsonArray(obj.Axioms(), termToJSON),
			"functionPostAxioms": jsonArray(obj.FunctionPostAxioms(), termToJSON),
			"macros":             macros,
		}
	})
}

// StackTraceElement_writer: a java.lang.StackTraceElement is the rendered frame, as in rt.StackTraceOf.
func (*ViperIDEProtocolT) StackTraceElement_writer() RootJsonFormat[string] {
	return liftJsonWriter(func(obj string) any { return obj })
}

func (v *ViperIDEProtocolT) ExceptionReport_writer() RootJsonFormat[*silver.ExceptionReport] {
	return liftJsonWriter(func(obj *silver.ExceptionReport) any {
		return map[string]any{
			"message":    rt.Str(obj.E()),
			"stacktrace": jsonArray(rt.StackTraceOf(obj.E()), v.StackTraceElement_writer().ToJson),
		}
	})
}

func (v *ViperIDEProtocolT) InvalidArgumentsReport_writer() RootJsonFormat[*silver.InvalidArgumentsReport] {
	return liftJsonWriter(func(obj *silver.InvalidArgumentsReport) any {
		return map[string]any{
			"tool":   obj.Tool_signature(),
			"errors": jsonArray(obj.Errors(), v.AbstractError_writer().ToJson),
		}
	})
}

func (*ViperIDEProtocolT) BackendSubProcessReport_writer() RootJsonFormat[*silver.BackendSubProcessReport] {
	return liftJsonWriter(func(obj *silver.BackendSubProcessReport) any {
		var pidValue any // JsNull
		if pid, ok := obj.Pid_maybe().Unpack(); ok {
			pidValue = pid
		}
		return map[string]any{
			"tool":        obj.Tool_signature(),
			"process_exe": obj.Process_exe(),
			"phase":       obj.Phase().String(),
			"pid":         pidValue,
		}
	})
}

func (*ViperIDEProtocolT) Dependency_writer() RootJsonFormat[silver.Dependency] {
	return liftJsonWriter(func(obj silver.Dependency) any {
		return map[string]any{
			"name":     obj.Name(),
			"version":  obj.Version(),
			"location": obj.Location(),
		}
	})
}

func (v *ViperIDEProtocolT) ExternalDependenciesReport_writer() RootJsonFormat[*silver.ExternalDependenciesReport] {
	return liftJsonWriter(func(obj *silver.ExternalDependenciesReport) any {
		return jsonArray(obj.Deps(), v.Dependency_writer().ToJson)
	})
}

func (v *ViperIDEProtocolT) WarningsDuringParsing_writer() RootJsonFormat[*silver.WarningsDuringParsing] {
	return liftJsonWriter(func(obj *silver.WarningsDuringParsing) any {
		return jsonArray(rt.Up[silver.AbstractError](obj.Warnings()), v.AbstractError_writer().ToJson)
	})
}

func (v *ViperIDEProtocolT) WarningsDuringTypechecking_writer() RootJsonFormat[*silver.WarningsDuringTypechecking] {
	return liftJsonWriter(func(obj *silver.WarningsDuringTypechecking) any {
		return jsonArray(rt.Up[silver.AbstractError](obj.Warnings()), v.AbstractError_writer().ToJson)
	})
}

func (v *ViperIDEProtocolT) WarningsDuringVerification_writer() RootJsonFormat[*silver.WarningsDuringVerification] {
	return liftJsonWriter(func(obj *silver.WarningsDuringVerification) any {
		return jsonArray(rt.Up[silver.AbstractError](obj.Warnings()), v.AbstractError_writer().ToJson)
	})
}

func (*ViperIDEProtocolT) SimpleMessage_writer() RootJsonFormat[silver.SimpleMessage] {
	return liftJsonWriter(func(obj silver.SimpleMessage) any {
		return map[string]any{"text": obj.Text()}
	})
}

func (*ViperIDEProtocolT) PongMessage_writer() RootJsonFormat[*silver.PongMessage] {
	return liftJsonWriter(func(obj *silver.PongMessage) any {
		return map[string]any{"msg": obj.Text()}
	})
}

func (*ViperIDEProtocolT) QuantifierInstantiationsMessage_writer() RootJsonFormat[*silver.QuantifierInstantiationsMessage] {
	return liftJsonWriter(func(obj *silver.QuantifierInstantiationsMessage) any {
		return map[string]any{
			"quantifier":     obj.Quantifier(),
			"instantiations": obj.Instantiations(),
			"max_gen":        obj.Max_gen(),
			"max_cost":       obj.Max_cost(),
		}
	})
}

func (*ViperIDEProtocolT) QuantifierChosenTriggersMessage_writer() RootJsonFormat[*silver.QuantifierChosenTriggersMessage] {
	return liftJsonWriter(func(obj *silver.QuantifierChosenTriggersMessage) any {
		return map[string]any{
			"quantifier_type": obj.Quant_type(),
			"quantifier":      rt.Str(obj.Quantifier()),
			"triggers": jsonArray(obj.Triggers(), func(trigger *silver.Trigger) any {
				return jsonArray(trigger.Exps(), func(exp silver.Exp) any { return rt.Str(exp) })
			}),
		}
	})
}

func (*ViperIDEProtocolT) VerificationTerminationMessage_writer() RootJsonFormat[*silver.VerificationTerminationMessage] {
	return liftJsonWriter(func(obj *silver.VerificationTerminationMessage) any {
		return map[string]any{"msg": obj.Name()}
	})
}

func (*ViperIDEProtocolT) BenchmarkingMessage_writer() RootJsonFormat[*silver.BenchmarkingMessage] {
	return liftJsonWriter(func(obj *silver.BenchmarkingMessage) any {
		return map[string]any{
			"category": obj.Category(),
			"payload":  obj.Payload(),
		}
	})
}

func (*ViperIDEProtocolT) BlockReachedMessage_writer() RootJsonFormat[*silver.BlockReachedMessage] {
	return liftJsonWriter(func(obj *silver.BlockReachedMessage) any {
		return map[string]any{
			"method_name": obj.MethodName(),
			"label":       obj.Label(),
			"path_id":     obj.PathId(),
		}
	})
}

func (*ViperIDEProtocolT) BlockFailureMessage_writer() RootJsonFormat[*silver.BlockFailureMessage] {
	return liftJsonWriter(func(obj *silver.BlockFailureMessage) any {
		return map[string]any{
			"method_name": obj.MethodName(),
			"label":       obj.Label(),
			"path_id":     obj.PathId(),
		}
	})
}

func (*ViperIDEProtocolT) PathProcessedMessage_writer() RootJsonFormat[*silver.PathProcessedMessage] {
	return liftJsonWriter(func(obj *silver.PathProcessedMessage) any {
		return map[string]any{
			"method_name": obj.MethodName(),
			"path_id":     obj.PathId(),
			"result":      obj.Result(),
		}
	})
}

func (*ViperIDEProtocolT) VerifierStateMessage_writer() RootJsonFormat[*silver.VerifierStateMessage] {
	return liftJsonWriter(func(obj *silver.VerifierStateMessage) any {
		return map[string]any{"verifier_state": obj.State().String()}
	})
}

func (v *ViperIDEProtocolT) Message_writer() RootJsonFormat[silver.Message] {
	return liftJsonWriter(func(obj silver.Message) any {
		var msg_body any
		switch m := obj.(type) {
		case silver.AstConstructionResultMessage:
			msg_body = v.AstConstructionMessage_writer().ToJson(m)
		case silver.VerificationResultMessage:
			msg_body = v.VerifResultMessage_writer().ToJson(m)
		case *silver.StatisticsReport:
			msg_body = v.StatisticsReport_writer().ToJson(m)
		case *silver.ProgramOutlineReport:
			msg_body = v.ProgramOutlineReport_writer().ToJson(m)
		case *silver.ProgramDefinitionsReport:
			msg_body = v.ProgramDefinitionsReport_writer().ToJson(m)
		case *silver.ExecutionTraceReport:
			msg_body = v.SymbExLogReport_writer().ToJson(m)
		case *silver.ExceptionReport:
			msg_body = v.ExceptionReport_writer().ToJson(m)
		case *silver.InvalidArgumentsReport:
			msg_body = v.InvalidArgumentsReport_writer().ToJson(m)
		case *silver.BackendSubProcessReport:
			msg_body = v.BackendSubProcessReport_writer().ToJson(m)
		case *silver.ExternalDependenciesReport:
			msg_body = v.ExternalDependenciesReport_writer().ToJson(m)
		case *silver.WarningsDuringParsing:
			msg_body = v.WarningsDuringParsing_writer().ToJson(m)
		case *silver.WarningsDuringTypechecking:
			msg_body = v.WarningsDuringTypechecking_writer().ToJson(m)
		case silver.SimpleMessage:
			msg_body = v.SimpleMessage_writer().ToJson(m)
		case *silver.QuantifierInstantiationsMessage:
			msg_body = v.QuantifierInstantiationsMessage_writer().ToJson(m)
		case *silver.QuantifierChosenTriggersMessage:
			msg_body = v.QuantifierChosenTriggersMessage_writer().ToJson(m)
		case *silver.VerificationTerminationMessage:
			msg_body = v.VerificationTerminationMessage_writer().ToJson(m)
		case *silver.PProgramReport:
			msg_body = m.SemanticAnalysisSuccess()
		case *silver.WarningsDuringVerification:
			msg_body = v.WarningsDuringVerification_writer().ToJson(m)
		case *silver.BenchmarkingMessage:
			msg_body = v.BenchmarkingMessage_writer().ToJson(m)
		case *silver.BlockReachedMessage:
			msg_body = v.BlockReachedMessage_writer().ToJson(m)
		case *silver.BlockFailureMessage:
			msg_body = v.BlockFailureMessage_writer().ToJson(m)
		case *silver.PathProcessedMessage:
			msg_body = v.PathProcessedMessage_writer().ToJson(m)
		case *silver.VerifierStateMessage:
			msg_body = v.VerifierStateMessage_writer().ToJson(m)
		default:
			panic(rt.NewMatchError(obj))
		}
		return map[string]any{
			"msg_type": obj.Name(),
			"msg_body": msg_body,
		}
	})
}

func (*ViperIDEProtocolT) JsonStreamingSupport() *akkahttp.JsonEntityStreamingSupport {
	start := akkahttp.NewByteString("")
	between := akkahttp.NewByteString("\n")
	end := akkahttp.NewByteString("")

	compactArrayRendering := akkahttp.NewFlow[akkahttp.ByteString]().Intersperse(start, between, end)
	// Method withFramingRendererFlow: Java DSL overrides Scala DSL. Who knows why? Use .asJava as a workaround.
	return akkahttp.EntityStreamingSupport.Json().WithFramingRendererFlow(compactArrayRendering.AsJava())
}
