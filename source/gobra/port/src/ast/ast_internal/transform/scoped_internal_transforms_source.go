// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Pinned Gobra Gobra.scala:351–355, InternalTransform.scala:27–29.
// Dormant source fold only; outer reporting/causal request selection is
// separate. No ordinary verifier call is redirected here.
package transform

import in "gobra-direct/ast/ast_internal"

// ScopedSourceInternalTransforms is the named source transformation chain
// for a program with the retained typed LookupTable. The original vector
// contains CGEdgesTerminationTransform and ConstantPropagation, and adds
// OverflowChecksTransform only if the config flag was set before the fold.
// Use the actual selected implementations, not a callback or legacy table
// fallback. The concrete Overflow transform changes members only; its
// TransformMembers retains the typed table from ConstantPropagation.
// The existing native node/vector occurrence and unknown structural
// admission residuals remain; technical failures are not source results.
func ScopedSourceInternalTransforms(program *in.Program, checkOverflows bool) (*in.Program,bool) {
    result,known:=scopedCGEdgesTransform(program)
    if !known{return nil,false}
    result,known=scopedConstantPropagation(result)
    if !known{return nil,false}
    if checkOverflows{
        result=(overflowChecksTransform{}).Transform(result)
    }
    return result,true
}
