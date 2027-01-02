// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source: BuiltInMemberTag.scala:240-328, Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant receiver product admission: the exact native case-object class,
// never a caller-supplied Name or Identifier method.
package base

func ReceiverBuiltinTagProduct(tag BuiltInMemberTag) (className, identifier string, method, known bool) {
    switch tag.(type) {
    case bufferSizeMethodTag: return "BufferSizeMethodTag","BufferSize",true,true
    case sendGivenPermMethodTag: return "SendGivenPermMethodTag","SendGivenPerm",true,true
    case sendGotPermMethodTag: return "SendGotPermMethodTag","SendGotPerm",true,true
    case recvGivenPermMethodTag: return "RecvGivenPermMethodTag","RecvGivenPerm",true,true
    case recvGotPermMethodTag: return "RecvGotPermMethodTag","RecvGotPerm",true,true
    case initChannelMethodTag: return "InitChannelMethodTag","Init",true,true
    case createDebtChannelMethodTag: return "CreateDebtChannelMethodTag","CreateDebt",true,true
    case redeemChannelMethodTag: return "RedeemChannelMethodTag","Redeem",true,true
    case isChannelMPredTag: return "IsChannelMPredTag","IsChannel",false,true
    case sendChannelMPredTag: return "SendChannelMPredTag","SendChannel",false,true
    case recvChannelMPredTag: return "RecvChannelMPredTag","RecvChannel",false,true
    case closedMPredTag: return "ClosedMPredTag","Closed",false,true
    case closureDebtMPredTag: return "ClosureDebtMPredTag","ClosureDebt",false,true
    case tokenMPredTag: return "TokenMPredTag","Token",false,true
    default: return "","",false,false
    }
}
