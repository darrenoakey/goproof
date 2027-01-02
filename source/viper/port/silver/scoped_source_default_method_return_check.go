// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Actual Method.checkReturnsNotUsedInPreconditions, Program.scala444–455,
// using the selected original Visitor.reduceTree and strict Vector filter.
package silver

import "gobra-direct/viper/deps/sourcewriterlist"

func scopedSourceMethodReturnCheckUnavailable(){panic(SourceAnnotationInfoUnavailable{Stage:"actual source Method.checkReturnsNotUsedInPreconditions"})}
func scopedSourceMethodReturnCheck(x *Method,f ScopedSourceDefaultMethodFields)sourcewriterlist.List[*ConsistencyError]{
    actual,known:=x.checkReturnsNotUsedInPreconditions.GetQualified(func()([]*ConsistencyError,bool){
        result,k:=sourceMethodReturnCheckFrom(SourceDomainSeqVector(f.Pres),SourceDomainSeqVector(f.Returns));if !k{return nil,false}
        x.sourceDefaultMethod.returnCheck=result;return result.Values(),true
    },func(v []*ConsistencyError)bool{return sourceProgramListMatches(x.sourceDefaultMethod.returnCheck,v)})
    result:=x.sourceDefaultMethod.returnCheck
    if !known||!sourceProgramListMatches(result,actual){scopedSourceMethodReturnCheckUnavailable()}
    return result
}
