// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala177, ParseTreeTranslator.scala806–810, 865–869;
// GhostLessPrinter.scala60–61, 92–155. Retain the positioned expression
// list and preserve the existing Vector in synthetic multi/empty copies.
package frontend

type SourceVarDeclRightVector = SourceMeasureTupleVector

func NewSourceVarDeclRightVectorFromMapped(values []PExpression) SourceVarDeclRightVector {
    return NewSourceMeasureTupleVectorFromMapped(values)
}

func NewSourceVarDeclRightVectorFromFlatMapped(values []PExpression) SourceVarDeclRightVector {
    return NewSourceMeasureTupleVectorFromBuilderResult(values)
}
