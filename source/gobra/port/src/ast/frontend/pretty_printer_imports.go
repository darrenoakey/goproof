// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: Gobra ast/frontend/PrettyPrinter.scala, DefaultPrettyPrinter import dispatch.
package frontend

// FrontendImportDocs is the existing pretty-printer primitive and expression
// surface used by showImport. The concrete Doc still belongs to Kiama's port.
type FrontendImportDocs[Doc any] interface {
	Text(string) Doc
	Line() Doc
	Space() Doc
	Concat(Doc, Doc) Doc
	VCat([]Doc) Doc
	ShowExpr(PExpression) Doc
	PrettyLayout(doc Doc, width int, defaultIndent int) string
}

func ShowFrontendImport[Doc any](printer FrontendImportDocs[Doc], decl PImport) Doc {
	withSpace := func(left, right Doc) Doc {
		return printer.Concat(printer.Concat(left, printer.Space()), right)
	}
	showPres := func(pres []PExpression) Doc {
		documents := make([]Doc, len(pres))
		for i, pre := range pres {
			documents[i] = printer.Concat(printer.Text("importRequires"), printer.ShowExpr(pre))
		}
		return printer.VCat(documents)
	}
	prefix := func(pres []PExpression) Doc {
		return printer.Concat(printer.Concat(showPres(pres), printer.Line()), printer.Text("import"))
	}

	switch node := decl.(type) {
	case *PExplicitQualifiedImport:
		if _, wildcard := node.Qualifier.(*PWildcard); wildcard {
			return withSpace(withSpace(prefix(node.Pres.Values()), printer.Text("_")), printer.Text(node.Path))
		}
		// PDefLikeId has two concrete source variants. PWildcard was handled
		// by the preceding case; DefaultPrettyPrinter.showId returns .name.
		head := prefix(node.Pres.Values())
		id := node.Qualifier.(*PIdnDef)
		return withSpace(withSpace(head, printer.Text(id.Name)), printer.Text(node.Path))
	case *PImplicitQualifiedImport:
		return withSpace(prefix(node.Pres.Values()), printer.Text(node.Path))
	case *PUnqualifiedImport:
		return withSpace(withSpace(prefix(node.Pres.Values()), printer.Text(".")), printer.Text(node.Path))
	default:
		panic("unmapped PImport case")
	}
}

func FormatFrontendImport[Doc any](printer FrontendImportDocs[Doc], decl PImport) string {
	return printer.PrettyLayout(ShowFrontendImport(printer, decl), 80, 2)
}
