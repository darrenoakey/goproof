// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala281 and ParseTreeTranslator.scala865–869, 2007–2010:
// retain the actual positioned expression-list Vector before visiting the body.
package frontend

type SourceExprSwitchCaseLeftVector = SourceMeasureTupleVector

func NewSourceExprSwitchCaseLeftVectorFromMapped(values []PExpression) SourceExprSwitchCaseLeftVector {
    return NewSourceMeasureTupleVectorFromMapped(values)
}
