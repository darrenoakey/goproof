// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala175, ParseTreeTranslator.scala731–736,751–757,865–869:
// constant initializers retain the positioned expression-list Vector;
// omitted initializers receive fresh unpositioned cloned map results.
package frontend

type SourceConstRightVector = SourceMeasureTupleVector
func NewSourceConstRightVectorFromMapped(values []PExpression) SourceConstRightVector {
    return NewSourceMeasureTupleVectorFromMapped(values)
}
