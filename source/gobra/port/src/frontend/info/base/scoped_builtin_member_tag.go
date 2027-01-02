// Pinned Gobra BuiltInMemberTag.scala:203–329. Dormant source case-object domain.
package base

// Source singleton product prefix, not the tag's display name or identifier.
// Only the actual closed callable tag classes occur in Desugarer.memberProxy.
func ScopedSourceCallableTagPrefix(tag BuiltInMemberTag)(string,bool){
    switch tag.(type){
    case closeFunctionTag:return "CloseFunctionTag",true
    case appendFunctionTag:return "AppendFunctionTag",true
    case copyFunctionTag:return "CopyFunctionTag",true
    case invariantFunctionTag:return "InvariantFunctionTag",true
    case predTrueFPredTag:return "PredTrueFPredTag",true
    case bufferSizeMethodTag:return "BufferSizeMethodTag",true
    case sendGivenPermMethodTag:return "SendGivenPermMethodTag",true
    case sendGotPermMethodTag:return "SendGotPermMethodTag",true
    case recvGivenPermMethodTag:return "RecvGivenPermMethodTag",true
    case recvGotPermMethodTag:return "RecvGotPermMethodTag",true
    case initChannelMethodTag:return "InitChannelMethodTag",true
    case createDebtChannelMethodTag:return "CreateDebtChannelMethodTag",true
    case redeemChannelMethodTag:return "RedeemChannelMethodTag",true
    case isChannelMPredTag:return "IsChannelMPredTag",true
    case sendChannelMPredTag:return "SendChannelMPredTag",true
    case recvChannelMPredTag:return "RecvChannelMPredTag",true
    case closedMPredTag:return "ClosedMPredTag",true
    case closureDebtMPredTag:return "ClosureDebtMPredTag",true
    case tokenMPredTag:return "TokenMPredTag",true
    default:return "",false
    }
}
