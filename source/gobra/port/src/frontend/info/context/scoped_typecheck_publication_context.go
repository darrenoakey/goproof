// Private future CheckSources insertion helper; no current caller.
package context

import (
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/util"
)

type scopedTypeCheckMessageOwner interface {
    ScopedTypeCheckMessages(*info.ScopedRequestEvidence) []sourcebase.Message
}

func scopedJoinedTypeCheckMessages(t info.TypeInfoImpl,request *info.ScopedRequestEvidence) []sourcebase.Message {
    owner,ok:=t.(scopedTypeCheckMessageOwner)
    if !ok || request==nil {
        util.Violation("scoped TypeCheck requires a published concrete owner and the current request")
    }
    // Info.scala actual Errors demand, before the concrete owner
    // reserves its operation; never infer this call from Check Left.
    if !request.ObserveSourceTypeCheckDemand(){
        util.Violation("scoped source Errors demand requires its open Check producer")
    }
    return owner.ScopedTypeCheckMessages(request)
}
