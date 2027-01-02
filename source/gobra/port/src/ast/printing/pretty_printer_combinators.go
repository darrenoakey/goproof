// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/printing/PrettyPrinterCombinators.scala.
package printing

// PrettyPrinterCombinatorSelf describes the Kiama PrettyPrinter operations used
// by the Scala self type. Doc remains the associated document type of that printer.
type PrettyPrinterCombinatorSelf[Doc any] interface {
	EmptyDoc() Doc
	Line() Doc
	Concat(left, right Doc) Doc
	Nest(doc Doc) Doc
	Braces(doc Doc) Doc
}

type PrettyPrinterCombinators[Doc any] struct {
	Self PrettyPrinterCombinatorSelf[Doc]
}

func PrettyPrinterCombinatorsOpt[T, Doc any](p PrettyPrinterCombinators[Doc], x *T, f func(T) Doc) Doc {
	if x == nil {
		return p.Self.EmptyDoc()
	}
	return f(*x)
}

func (p PrettyPrinterCombinators[Doc]) Block(doc Doc) Doc {
	return p.Self.Braces(p.Self.Concat(p.Self.Nest(p.Self.Concat(p.Self.Line(), doc)), p.Self.Line()))
}

func (p PrettyPrinterCombinators[Doc]) Sequence(doc Doc) Doc {
	return p.Self.Nest(p.Self.Concat(p.Self.Line(), doc))
}

func (p PrettyPrinterCombinators[Doc]) Spec(doc Doc) Doc {
	return p.Self.Nest(p.Self.Concat(p.Self.Line(), doc))
}
