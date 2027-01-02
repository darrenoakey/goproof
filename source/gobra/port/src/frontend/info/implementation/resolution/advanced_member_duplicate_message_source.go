// Source: Gobra AdvancedMemberSet.scala:85-87; Kiama 2.3.0 Messaging.scala,
// Message(value,label), message(default severity Error, condition true).
// Dormant source-only prepared duplicate diagnostics, not generic Message equality.
package resolution

import (
    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend/sourcebase"
    "gobra-direct/viper/deps/scalachamp"
    "gobra-direct/util"
)

// Each Kiama message() invocation allocates an actual anonymous Message
// subclass object. Its inherited case-class product has value and label
// only; severity and positions are not product fields. The subject for
// ALL messages in one errors(src) invocation is the very same src object.
// Preserve that original reference for external positional lookup.
type preparedDuplicateMessage struct { value sourcebase.Message }

// PrepareDuplicateMessages builds the actual result of
// duplicates.flatMap(n => message(src, ...)).toVector. Admission certifies
// the whole source subject hash and a pure preview of its exact formatter.
// Unsupported subject or display is unknown, not an empty diagnostic list.
// Do not evaluate the subject or format when the duplicate set is empty.
func (s *PreparedAdvancedMemberSet[M]) PrepareDuplicateMessages(src ast.PType, admit func()(uint32,string,bool)) ([]sourcebase.Message,bool) {
    if s==nil||!s.UsesMemberNameDomain(s.domain)||admit==nil{return nil,false}
    if s.duplicates.Len()==0{return sourcebase.NoMessages(),true}
    // Only the actual closed source caller subject classes are supported.
    switch x:=src.(type){
    case *ast.PInterfaceType:if x==nil{return nil,false}
    case *ast.PStructType:if x==nil{return nil,false}
    case *ast.PAdtType:if x==nil{return nil,false}
    default:return nil,false
    }
    subjectHash,preview,known:=admit();if !known{return nil,false}
    if _,ok:=util.ScalaUTF16StringHash(preview);!ok{return nil,false}
    valid:=func(m *preparedDuplicateMessage)bool{
        return m!=nil&&m.value.Subject==src&&m.value.Severity==sourcebase.Error
    }
    ops,ok:=scalachamp.NewOps(
        func(m *preparedDuplicateMessage)(uint32,bool){
            if !valid(m){return 0,false}
            label,ok:=util.ScalaUTF16StringHash(m.value.Label);if !ok{return 0,false}
            return util.ScalaCaseClassValueHash("Message",subjectHash,label)
        },
        func(l,r *preparedDuplicateMessage)(bool,bool){
            if !valid(l)||!valid(r){return false,false}
            // Both exact same subject references, hence reflexive source
            // subject equality. This cannot compare arbitrary subjects.
            return l.value.Label==r.value.Label,true
        },
        func(l,r *preparedDuplicateMessage)(bool,bool){
            if !valid(l)||!valid(r){return false,false}
            return l==r,true
        })
    if !ok{return nil,false}
    messages,ok:=scalachamp.FlatMap(s.duplicates,ops,func(n MemberNameReference)(scalachamp.Batch[*preparedDuplicateMessage],bool){
        name,ok:=n.Text();if !ok{return scalachamp.Batch[*preparedDuplicateMessage]{},false}
        // Preserve source lazy formatted access for admitted subjects, in
        // duplicate traversal order (the source interpolates src every time).
        text:=src.String()
        if text!=preview{return scalachamp.Batch[*preparedDuplicateMessage]{},false}
        label:="type "+text+" has member "+name+" more than once"
        values:=sourcebase.MessageOf(src,label,sourcebase.Error,true)
        if len(values)!=1{return scalachamp.Batch[*preparedDuplicateMessage]{},false}
        return scalachamp.Values([]*preparedDuplicateMessage{{value:values[0]}}),true
    })
    if !ok{return nil,false}
    // Set builder's actual factory (rather than input/result cardinality)
    // determines small/CHAMP traversal, including exact collisions.
    out:=make([]sourcebase.Message,0,messages.Len())
    if !messages.Each(func(m *preparedDuplicateMessage)bool{
        if !valid(m){return false};out=append(out,m.value);return true
    }){return nil,false}
    return out,true
}
