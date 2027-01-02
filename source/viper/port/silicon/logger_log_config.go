// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/logger/LogConfig.scala

package silicon

import (
	"bytes"
	"encoding/json"
	"strings"

	"gobra-direct/viper/rt"
)

// LogConfig is the configuration of the symbolic execution logger.
type LogConfig struct {
	isBlackList    bool
	includeStore   bool
	includeHeap    bool
	includeOldHeap bool
	includePcs     bool
	recordConfigs  []*RecordConfig
}

// NewLogConfig constructs a LogConfig.
func NewLogConfig(isBlackList bool, includeStore bool, includeHeap bool, includeOldHeap bool, includePcs bool,
	recordConfigs []*RecordConfig) *LogConfig {
	return &LogConfig{
		isBlackList:    isBlackList,
		includeStore:   includeStore,
		includeHeap:    includeHeap,
		includeOldHeap: includeOldHeap,
		includePcs:     includePcs,
		recordConfigs:  recordConfigs,
	}
}

func (c *LogConfig) IsBlackList() bool              { return c.isBlackList }
func (c *LogConfig) IncludeStore() bool             { return c.includeStore }
func (c *LogConfig) IncludeHeap() bool              { return c.includeHeap }
func (c *LogConfig) IncludeOldHeap() bool           { return c.includeOldHeap }
func (c *LogConfig) IncludePcs() bool               { return c.includePcs }
func (c *LogConfig) RecordConfigs() []*RecordConfig { return c.recordConfigs }

func (*LogConfig) ProductPrefix() string { return "LogConfig" }
func (c *LogConfig) ProductElements() []any {
	return []any{c.isBlackList, c.includeStore, c.includeHeap, c.includeOldHeap, c.includePcs, c.recordConfigs}
}

// GetRecordConfig is LogConfig.getRecordConfig.
func (c *LogConfig) GetRecordConfig(d DataRecord) rt.Option[*RecordConfig] {
	for _, rc := range c.recordConfigs {
		if rc.kind == d.ToTypeString() {
			if value, ok := rc.value.Unpack(); ok {
				if value == d.ToSimpleString() {
					return rt.Some(rc)
				}
			} else {
				return rt.Some(rc)
			}
		}
	}
	return rt.None[*RecordConfig]()
}

// LogConfigObjT is the companion object of LogConfig.
type LogConfigObjT struct{ _ byte }

var LogConfigObj = &LogConfigObjT{}

// Default is LogConfig.default().
func (*LogConfigObjT) Default() *LogConfig {
	return NewLogConfig(
		true,
		false, false, false, false,
		[]*RecordConfig{})
}

// RecordConfig is a record filter configuration entry.
type RecordConfig struct {
	kind  string
	value rt.Option[string]
}

// NewRecordConfig constructs a RecordConfig.
func NewRecordConfig(kind string, value rt.Option[string]) *RecordConfig {
	return &RecordConfig{kind: kind, value: value}
}

func (c *RecordConfig) Kind() string             { return c.kind }
func (c *RecordConfig) Value() rt.Option[string] { return c.value }

func (*RecordConfig) ProductPrefix() string { return "RecordConfig" }
func (c *RecordConfig) ProductElements() []any {
	return []any{c.kind, c.value}
}

// LogConfigProtocolT is the object LogConfigProtocol extends DefaultJsonProtocol.
//
// A JsValue is the Go value of encoding/json: map[string]any, []any, string, json.Number, bool or nil. The readers panic
// with the message of spray-json's DeserializationException.
type LogConfigProtocolT struct{ _ byte }

var LogConfigProtocol = &LogConfigProtocolT{}

// logConfigField is `fromField` of spray-json's ProductFormats for a field that is no Option.
func logConfigField[T any](value any, fieldName string, read func(any) T) T {
	fields, ok := value.(map[string]any)
	if !ok {
		panic(rt.NewRuntimeException("Object expected in field '" + fieldName + "'"))
	}
	v, ok := fields[fieldName]
	if !ok {
		panic(rt.NewRuntimeException("Object is missing required member '" + fieldName + "'"))
	}
	return read(v)
}

// logConfigOptionField is `fromField` for an Option field: a missing member is None.
func logConfigOptionField[T any](value any, fieldName string, read func(any) T) rt.Option[T] {
	if fields, ok := value.(map[string]any); ok {
		if _, ok := fields[fieldName]; !ok {
			return rt.None[T]()
		}
	}
	return logConfigField(value, fieldName, func(v any) rt.Option[T] {
		if v == nil {
			return rt.None[T]()
		}
		return rt.Some(read(v))
	})
}

func logConfigReadBoolean(v any) bool {
	b, ok := v.(bool)
	if !ok {
		panic(rt.NewRuntimeException("Expected JsBoolean, but got " + logConfigCompactPrint(v)))
	}
	return b
}

func logConfigReadString(v any) string {
	s, ok := v.(string)
	if !ok {
		panic(rt.NewRuntimeException("Expected String as JsString, but got " + logConfigCompactPrint(v)))
	}
	return s
}

func logConfigReadList[T any](v any, read func(any) T) []T {
	elements, ok := v.([]any)
	if !ok {
		panic(rt.NewRuntimeException("Expected List as JsArray, but got " + logConfigCompactPrint(v)))
	}
	return rt.Map1(elements, read)
}

// logConfigCompactPrint is JsValue.toString.
func logConfigCompactPrint(v any) string {
	var out bytes.Buffer
	encoder := json.NewEncoder(&out)
	encoder.SetEscapeHTML(false)
	if err := encoder.Encode(v); err != nil {
		panic(rt.NewRuntimeException(err.Error()))
	}
	return strings.TrimSuffix(out.String(), "\n")
}

// recordConfigFormat has to appear before logConfigFormat!

// RecordConfigFormat is `implicit val recordConfigFormat = jsonFormat2(RecordConfig.apply)`: its write and read.
func (*LogConfigProtocolT) RecordConfigFormat() (write func(*RecordConfig) any, read func(any) *RecordConfig) {
	write = func(rc *RecordConfig) any {
		fields := map[string]any{"kind": rc.kind}
		if v, ok := rc.value.Unpack(); ok {
			fields["value"] = v
		}
		return fields
	}
	read = func(value any) *RecordConfig {
		kind := logConfigField(value, "kind", logConfigReadString)
		v := logConfigOptionField(value, "value", logConfigReadString)
		return NewRecordConfig(kind, v)
	}
	return write, read
}

// LogConfigFormat is `implicit val logConfigFormat = jsonFormat6(LogConfig.apply)`: its write and read.
func (p *LogConfigProtocolT) LogConfigFormat() (write func(*LogConfig) any, read func(any) *LogConfig) {
	writeRecordConfig, readRecordConfig := p.RecordConfigFormat()
	write = func(c *LogConfig) any {
		return map[string]any{
			"isBlackList":    c.isBlackList,
			"includeStore":   c.includeStore,
			"includeHeap":    c.includeHeap,
			"includeOldHeap": c.includeOldHeap,
			"includePcs":     c.includePcs,
			"recordConfigs":  rt.Map1(c.recordConfigs, writeRecordConfig),
		}
	}
	read = func(value any) *LogConfig {
		isBlackList := logConfigField(value, "isBlackList", logConfigReadBoolean)
		includeStore := logConfigField(value, "includeStore", logConfigReadBoolean)
		includeHeap := logConfigField(value, "includeHeap", logConfigReadBoolean)
		includeOldHeap := logConfigField(value, "includeOldHeap", logConfigReadBoolean)
		includePcs := logConfigField(value, "includePcs", logConfigReadBoolean)
		recordConfigs := logConfigField(value, "recordConfigs", func(v any) []*RecordConfig {
			return logConfigReadList(v, readRecordConfig)
		})
		return NewLogConfig(isBlackList, includeStore, includeHeap, includeOldHeap, includePcs, recordConfigs)
	}
	return write, read
}
