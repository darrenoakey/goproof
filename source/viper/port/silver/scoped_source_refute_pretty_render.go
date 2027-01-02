// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original RefutePlugin.scala92 and RefuteErrors.scala35 interpolation
// of the original Refute.exp, actual Node.toString PrettyPrinter.
package silver
func sourcePrettyRenderRefutationNode(n ErrorNode)(string,bool){
 exp,k:=n.(Exp);if !k||!sourcePureFunctionNodeOwned(exp){return "",false}
 return sourceTerminationExpString(exp)
}
