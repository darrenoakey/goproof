// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
package silver
func sourceVerificationErrorMarked(e AbstractVerificationError)bool{
 switch x:=e.(type){
 case *Internal:return x!=nil&&x.sourceSiliconInternal!=nil
 case *AssertFailed:return x!=nil&&x.sourceAssertFailed!=nil
 case *RefuteFailed:return x!=nil&&x.sourceFailed!=nil
 case *PreconditionInAppFalse:return x!=nil&&x.sourcePrecondition!=nil
 case *PredicateInstanceNoAccess:return x!=nil&&x.sourceNoAccess!=nil
 case *FunctionTerminationError:return x!=nil&&x.sourceError!=nil
 case *MethodTerminationError:return x!=nil&&x.sourceError!=nil
 case *LoopTerminationError:return x!=nil&&x.sourceError!=nil
 }
 return false
}
