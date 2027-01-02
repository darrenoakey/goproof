// Source: Silver src/main/scala/viper/silver/verifier/ModelParser.scala

package silver

import (
	"gobra-direct/viper/deps/fastparse"
	"gobra-direct/viper/rt"
)

// ModelParserT is the object ModelParser.
type ModelParserT struct{ _ byte }

var ModelParser = &ModelParserT{}

// ModelEntry is ModelParser.modelEntry: P[(String, ModelEntry)].
func (*ModelParserT) ModelEntry() fastparse.P[rt.Tuple2[string, ModelEntry]] {
	return fastparse.Def("modelEntry", func() fastparse.P[rt.Tuple2[string, ModelEntry]] {
		// Do not allow newlines between "->" and the definition.
		// Otherwise, if there is no definition, we could parse the id in the next line as the value here.
		ws := FastParserCompanion.WhitespaceWithoutNewlineOrComments()
		p := fastparse.Seq2WS(
			fastparse.Seq2WS(ModelParser.Idnuse(), fastparse.Lit("->"), ws),
			fastparse.Opt(ModelParser.Definition()), ws)
		return fastparse.Map(p,
			func(t rt.Tuple2[rt.Tuple2[string, fastparse.Unit], rt.Option[ModelEntry]]) rt.Tuple2[string, ModelEntry] {
				i := t.F1.F1
				if e, ok := t.F2.Unpack(); ok {
					return rt.T2(i, e)
				}
				return rt.T2[string, ModelEntry](i, UnspecifiedEntry)
			})
	})
}

// The rules below use FastParserCompanion.whitespace, the whitespace of the parsing context, unlike the modelEntry rule above.

// Identifier is ModelParser.identifier: P(CharIn("0-9", "A-Z", "a-z", "[]\"'#+\\-*/:=!$_@<>.%~").repX(1)).
// note that the dash/minus character '-' needs to be escaped by double backslashes such that it is not interpreted as a range
func (*ModelParserT) Identifier() fastparse.P[fastparse.Unit] {
	return fastparse.Def("identifier", func() fastparse.P[fastparse.Unit] {
		return fastparse.Map(
			fastparse.RepOf(
				fastparse.CharIn("0-9", "A-Z", "a-z", "[]\"'#+\\-*/:=!$_@<>.%~"),
				fastparse.RepOpts{Min: 1, Max: fastparse.MaxRep, Exactly: -1, NoWS: true}),
			func([]fastparse.Unit) fastparse.Unit { return fastparse.Unit{} })
	})
}

// Idnuse is ModelParser.idnuse: P(identifier).!.filter(a => a != "else" && a != "let" && a != "->").
func (*ModelParserT) Idnuse() fastparse.P[string] {
	return fastparse.Def("idnuse", func() fastparse.P[string] {
		return fastparse.Filter(fastparse.Capture(ModelParser.Identifier()), func(a string) bool {
			return a != "else" && a != "let" && a != "->"
		})
	})
}

// Numeral is ModelParser.numeral: P(CharIn("0-9").repX(1)).
func (*ModelParserT) Numeral() fastparse.P[fastparse.Unit] {
	return fastparse.Def("numeral", func() fastparse.P[fastparse.Unit] {
		return fastparse.Map(
			fastparse.RepOf(fastparse.CharIn("0-9"),
				fastparse.RepOpts{Min: 1, Max: fastparse.MaxRep, Exactly: -1, NoWS: true}),
			func([]fastparse.Unit) fastparse.Unit { return fastparse.Unit{} })
	})
}

// Definition is ModelParser.definition: P(mapping | value).
func (*ModelParserT) Definition() fastparse.P[ModelEntry] {
	return fastparse.Def("definition", func() fastparse.P[ModelEntry] {
		return fastparse.Alt(ModelParser.Mapping(),
			fastparse.Map(ModelParser.Value(), func(v ValueEntry) ModelEntry { return v }))
	})
}

// Mapping is ModelParser.mapping: P("{" ~/ mappingContent ~ "}").
func (*ModelParserT) Mapping() fastparse.P[ModelEntry] {
	return fastparse.Def("mapping", func() fastparse.P[ModelEntry] {
		return fastparse.Map(
			fastparse.Seq2(fastparse.Seq2(fastparse.Cut(fastparse.Lit("{")), ModelParser.MappingContent()), fastparse.Lit("}")),
			func(t rt.Tuple2[rt.Tuple2[fastparse.Unit, ModelEntry], fastparse.Unit]) ModelEntry { return t.F1.F2 })
	})
}

// MappingContent is ModelParser.mappingContent: P(options | default).
func (*ModelParserT) MappingContent() fastparse.P[ModelEntry] {
	return fastparse.Def("mappingContent", func() fastparse.P[ModelEntry] {
		return fastparse.Alt(ModelParser.Options(), ModelParser.Default())
	})
}

// Options is ModelParser.options: P(option.rep(1) ~ ("else" ~ "->" ~ value).?).
// options consists of at least one option. If there are no options but only a single default value, the `default`
// parser in `mappingContent` handles this case.
func (*ModelParserT) Options() fastparse.P[ModelEntry] {
	return fastparse.Def("options", func() fastparse.P[ModelEntry] {
		opts := fastparse.RepOf(ModelParser.Option(),
			fastparse.RepOpts{Min: 1, Max: fastparse.MaxRep, Exactly: -1})
		elseArrow := fastparse.Map(
			fastparse.Seq2(fastparse.Lit("else"), fastparse.Lit("->")),
			func(rt.Tuple2[fastparse.Unit, fastparse.Unit]) fastparse.Unit { return fastparse.Unit{} })
		deflt := fastparse.Opt(fastparse.Map(
			fastparse.Seq2(elseArrow, ModelParser.Value()),
			func(t rt.Tuple2[fastparse.Unit, ValueEntry]) ValueEntry { return t.F2 }))
		return fastparse.Map(
			fastparse.Seq2(opts, deflt),
			func(t rt.Tuple2[[]rt.Tuple2[[]ValueEntry, ValueEntry], rt.Option[ValueEntry]]) ModelEntry {
				options := rt.EmptyMap[[]ValueEntry, ValueEntry]()
				for _, opt := range t.F1 {
					options = options.Updated(opt.F1, opt.F2)
				}
				var d ValueEntry
				if dv, ok := t.F2.Unpack(); ok {
					d = dv
				} else {
					d = UnspecifiedEntry
				}
				return NewMapEntry(options, d)
			})
	})
}

// Option is ModelParser.option: P(value.rep(1) ~ "->" ~ value).
func (*ModelParserT) Option() fastparse.P[rt.Tuple2[[]ValueEntry, ValueEntry]] {
	return fastparse.Def("option", func() fastparse.P[rt.Tuple2[[]ValueEntry, ValueEntry]] {
		vals := fastparse.RepOf(ModelParser.Value(),
			fastparse.RepOpts{Min: 1, Max: fastparse.MaxRep, Exactly: -1})
		return fastparse.Map(
			fastparse.Seq2(fastparse.Seq2(vals, fastparse.Lit("->")), ModelParser.Value()),
			func(t rt.Tuple2[rt.Tuple2[[]ValueEntry, fastparse.Unit], ValueEntry]) rt.Tuple2[[]ValueEntry, ValueEntry] {
				return rt.T2(t.F1.F1, t.F2)
			})
	})
}

// Default is ModelParser.default: P(("else" ~ "->").? ~ value).map(... resolveFunctionDefinition)
// depending on Z3 options, we seem to get an "else ->" before the default value
// or not, so we match both.
func (*ModelParserT) Default() fastparse.P[ModelEntry] {
	return fastparse.Def("default", func() fastparse.P[ModelEntry] {
		elseArrow := fastparse.Opt(fastparse.Map(
			fastparse.Seq2(fastparse.Lit("else"), fastparse.Lit("->")),
			func(rt.Tuple2[fastparse.Unit, fastparse.Unit]) fastparse.Unit { return fastparse.Unit{} }))
		return fastparse.Map(
			fastparse.Seq2(elseArrow, ModelParser.Value()),
			func(t rt.Tuple2[rt.Option[fastparse.Unit], ValueEntry]) ModelEntry {
				return NewMapEntry(rt.EmptyMap[[]ValueEntry, ValueEntry](), t.F2).ResolveFunctionDefinition()
			})
	})
}

// Value is ModelParser.value: P(unspecified | let | constant | application).
func (*ModelParserT) Value() fastparse.P[ValueEntry] {
	return fastparse.Def("value", func() fastparse.P[ValueEntry] {
		return fastparse.Alt(ModelParser.Unspecified(), ModelParser.Let(), ModelParser.Constant(), ModelParser.Application())
	})
}

// modelParserSubstitute is the nested def substitute of ModelParser.let.
func modelParserSubstitute(entry ValueEntry, binding rt.Tuple2[string, ValueEntry]) ValueEntry {
	switch e := entry.(type) {
	case *UnspecifiedEntryT:
		return UnspecifiedEntry
	case *ConstantEntry:
		if rt.Equal(e.Value(), binding.F1) {
			return binding.F2
		}
		return entry
	case *ApplicationEntry:
		substituted := rt.Map1(e.Arguments(), func(a ValueEntry) ValueEntry {
			return modelParserSubstitute(a, binding)
		})
		return NewApplicationEntry(e.Name(), substituted)
	}
	panic(rt.NewMatchError(entry))
}

// Let is ModelParser.let: P("(let" ~ "(" ~ binding.rep(1) ~ ")" ~ value ~ ")").
func (*ModelParserT) Let() fastparse.P[ValueEntry] {
	return fastparse.Def("let", func() fastparse.P[ValueEntry] {
		bindings := fastparse.RepOf(ModelParser.Binding(),
			fastparse.RepOpts{Min: 1, Max: fastparse.MaxRep, Exactly: -1})
		p := fastparse.Seq2(
			fastparse.Seq2(
				fastparse.Seq2(
					fastparse.Seq2(fastparse.Lit("(let"), fastparse.Lit("(")),
					bindings),
				fastparse.Lit(")")),
			fastparse.Seq2(ModelParser.Value(), fastparse.Lit(")")))
		return fastparse.Map(p,
			func(t rt.Tuple2[rt.Tuple2[rt.Tuple2[rt.Tuple2[fastparse.Unit, fastparse.Unit], []rt.Tuple2[string, ValueEntry]], fastparse.Unit], rt.Tuple2[ValueEntry, fastparse.Unit]]) ValueEntry {
				bs := t.F1.F1.F2
				body := t.F2.F1
				current := body
				for _, b := range bs {
					current = modelParserSubstitute(current, b)
				}
				return current
			})
	})
}

// Binding is ModelParser.binding: P("(" ~ idnuse ~ value ~ ")").
func (*ModelParserT) Binding() fastparse.P[rt.Tuple2[string, ValueEntry]] {
	return fastparse.Def("binding", func() fastparse.P[rt.Tuple2[string, ValueEntry]] {
		p := fastparse.Seq2(
			fastparse.Seq2(
				fastparse.Seq2(fastparse.Lit("("), ModelParser.Idnuse()),
				ModelParser.Value()),
			fastparse.Lit(")"))
		return fastparse.Map(p,
			func(t rt.Tuple2[rt.Tuple2[rt.Tuple2[fastparse.Unit, string], ValueEntry], fastparse.Unit]) rt.Tuple2[string, ValueEntry] {
				return rt.T2(t.F1.F1.F2, t.F1.F2)
			})
	})
}

// Unspecified is ModelParser.unspecified: P("(#unspecified)").map(_ => UnspecifiedEntry).
func (*ModelParserT) Unspecified() fastparse.P[ValueEntry] {
	return fastparse.Def("unspecified", func() fastparse.P[ValueEntry] {
		return fastparse.Map(fastparse.Lit("(#unspecified)"), func(fastparse.Unit) ValueEntry {
			return UnspecifiedEntry
		})
	})
}

// Constant is ModelParser.constant: P(idnuse).map(ConstantEntry).
func (*ModelParserT) Constant() fastparse.P[ValueEntry] {
	return fastparse.Def("constant", func() fastparse.P[ValueEntry] {
		return fastparse.Map(ModelParser.Idnuse(), func(s string) ValueEntry {
			return NewConstantEntry(s)
		})
	})
}

// Application is ModelParser.application: P("(" ~ idnuse ~ value.rep ~ ")").
func (*ModelParserT) Application() fastparse.P[ValueEntry] {
	return fastparse.Def("application", func() fastparse.P[ValueEntry] {
		p := fastparse.Seq2(
			fastparse.Seq2(
				fastparse.Seq2(fastparse.Lit("("), ModelParser.Idnuse()),
				fastparse.Rep(ModelParser.Value())),
			fastparse.Lit(")"))
		return fastparse.Map(p,
			func(t rt.Tuple2[rt.Tuple2[rt.Tuple2[fastparse.Unit, string], []ValueEntry], fastparse.Unit]) ValueEntry {
				return NewApplicationEntry(t.F1.F1.F2, t.F1.F2)
			})
	})
}

// Model is ModelParser.model: P(Start ~ modelEntry.rep ~ End).map(entries2Model).
func (*ModelParserT) Model() fastparse.P[*Model] {
	return fastparse.Def("model", func() fastparse.P[*Model] {
		p := fastparse.Seq2(fastparse.Seq2(fastparse.Start, fastparse.Rep(ModelParser.ModelEntry())), fastparse.End)
		return fastparse.Map(p,
			func(t rt.Tuple2[rt.Tuple2[fastparse.Unit, []rt.Tuple2[string, ModelEntry]], fastparse.Unit]) *Model {
				return ModelParser.Entries2Model(t.F1.F2)
			})
	})
}

// Entries2Model is ModelParser.entries2Model.
func (*ModelParserT) Entries2Model(entries []rt.Tuple2[string, ModelEntry]) *Model {
	result := rt.EmptyMap[string, ModelEntry]()
	for _, e := range entries {
		key := e.F1
		if entry, ok := e.F2.(*MapEntry); ok {
			o := result.Get(key)
			if o.IsDefined() {
				if ex, ok := o.Get().(*MapEntry); ok {
					combined := NewMapEntry(ex.Options().PlusPlus(entry.Options()), ex.Default())
					result = result.Updated(key, combined)
				} else {
					result = result.Updated(key, entry)
				}
			} else {
				result = result.Updated(key, entry)
			}
		} else {
			result = result.Updated(key, e.F2)
		}
	}
	return NewModel(result)
}
