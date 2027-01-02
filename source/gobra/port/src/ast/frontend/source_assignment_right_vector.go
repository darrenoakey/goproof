// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala240 and ParseTreeTranslator.scala865–869, 1901–1931:
// retain the actual positioned expression-list Vector before assignment dispatch.
// GhostLessPrinter.scala57–58, 83–106, 116–143; GoifyingPrinter.scala177–191:
// retain unchanged copies or fresh builder results as appropriate.
package frontend

type SourceAssignmentRightVector = SourceMeasureTupleVector

func NewSourceAssignmentRightVectorFromMapped(values []PExpression) SourceAssignmentRightVector {
    return NewSourceMeasureTupleVectorFromMapped(values)
}

func NewSourceAssignmentRightVectorFromBuilderResult(values []PExpression) SourceAssignmentRightVector {
    return NewSourceMeasureTupleVectorFromBuilderResult(values)
}
