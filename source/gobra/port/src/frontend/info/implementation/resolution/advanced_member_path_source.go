// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Source Gobra AdvancedMemberSet.scala updatePath/surface/promote/
// promoteItf/ref/deref, baa53cceb32035d0edf36bad9f132a92a16d8d06.
// Dormant prepared collection operations, no ordinary member-map conversion.
package resolution

import (
    st "gobra-direct/frontend/info/base"
    "gobra-direct/viper/deps/scalachamp"
    "unicode/utf8"
)

// updatePath's original immutable Map.transform retains key representatives,
// shape and iteration order. Each evaluated f allocates a new source Vector
// and Record Tuple3. Preserve all old records/paths and the duplicates Set
// itself; a new AdvancedMemberSet is allocated even when transform returns
// the original empty map. No member hash/equality is needed by transform.
func (s *PreparedAdvancedMemberSet[M]) prepareUpdatePath(head func()(MemberPath,bool),increase bool) (*PreparedAdvancedMemberSet[M],bool) {
    if s==nil||!s.UsesMemberNameDomain(s.domain)||head==nil{return nil,false}
    same:=func(a,b *Record[M])(bool,bool){
        if a==nil||b==nil{return false,false}
        return a==b,true
    }
    internal,reuse,known:=scalachamp.MapTransform(s.internal,s.domain.records,
        func(_ MemberNameReference,r *Record[M])(*Record[M],bool){
            if r==nil||!r.sourceRecordKnown(){return nil,false}
            h,ok:=head();if !ok{return nil,false}
            path,ok:=r.sourceRecord.path.prepend(h);if !ok{return nil,false}
            length:=r.Length
            // Scala Int addition has signed 32-bit wrapping semantics.
            if increase{length=int(int32(uint32(r.Length)+1))}
            return newPreparedSourceRecord(r.Member,path,length)
        },same,same)
    if !known{return nil,false}
    if reuse{internal=s.internal}
    return &PreparedAdvancedMemberSet[M]{internal:internal,duplicates:s.duplicates,domain:s.domain},true
}

func (s *PreparedAdvancedMemberSet[M]) PrepareSurface() (*PreparedAdvancedMemberSet[M],bool) {
    return s.prepareUpdatePath(func()(MemberPath,bool){return sourceMemberUnderlying,true},false)
}

func (s *PreparedAdvancedMemberSet[M]) PreparePromote(f *st.Embbed,admit func(*st.Embbed)bool) (*PreparedAdvancedMemberSet[M],bool) {
    return s.prepareUpdatePath(func()(MemberPath,bool){
        if f==nil||admit==nil||!admit(f){return nil,false}
        return NewNext(f),true
    },true)
}

func (s *PreparedAdvancedMemberSet[M]) PreparePromoteItf(id string) (*PreparedAdvancedMemberSet[M],bool) {
    return s.prepareUpdatePath(func()(MemberPath,bool){
        if !utf8.ValidString(id){return nil,false}
        return NewEmbeddedInterface(id),true
    },true)
}

// The source ref prepends Deref, and deref prepends Ref. Keep that
// original path constructor reversal exactly; do not rename by intuition.
func (s *PreparedAdvancedMemberSet[M]) PrepareRef() (*PreparedAdvancedMemberSet[M],bool) {
    return s.prepareUpdatePath(func()(MemberPath,bool){return sourceMemberDeref,true},false)
}

func (s *PreparedAdvancedMemberSet[M]) PrepareDeref() (*PreparedAdvancedMemberSet[M],bool) {
    return s.prepareUpdatePath(func()(MemberPath,bool){return sourceMemberRef,true},false)
}
