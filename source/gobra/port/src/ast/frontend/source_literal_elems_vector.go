// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Gobra Ast.scala391–415,457, ParseTreeTranslator.scala1204–1219,
// 2624–2628. Literal elements and closure specification parameters
// are the same actual immutable keyed-element Vector type.
package frontend

type SourceLiteralElemsVector = SourceClosureSpecParamsVector

func NewSourceLiteralElemsVectorFromMapped(values []*PKeyedElement) SourceLiteralElemsVector {
    return NewSourceClosureSpecParamsVectorFromMapped(values)
}
