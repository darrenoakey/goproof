// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala496, ParseTreeTranslator.scala865–869, 1400–1425:
// invocation arguments use the same PExpression Vector carrier as measure
// tuples, including shared empty and nonempty fresh map/builder identities.
package frontend

type SourceInvokeArgsVector = SourceMeasureTupleVector

func NewSourceInvokeArgsVectorFromMapped(values []PExpression) SourceInvokeArgsVector {
    return NewSourceMeasureTupleVectorFromMapped(values)
}

// Vector(exp) and exprs.init.appended(unpacked) are unpositioned fresh
// results (empty Vector0 only when the source result is empty).
func NewSourceInvokeArgsVectorFromCreated(values []PExpression) SourceInvokeArgsVector {
    return NewSourceMeasureTupleVectorFromBuilderResult(values)
}
