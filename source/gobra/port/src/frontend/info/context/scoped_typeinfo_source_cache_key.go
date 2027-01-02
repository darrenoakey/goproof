// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06,
// Info.scala:303–320, PackageResolver.scala:35–42,
// TypeBounds.scala:15–28, TypeInfoImpl.scala:24–72.
// Private cache-generation prerequisite. No public constructor uses it.
package context

import (
    "crypto/md5"
    "encoding/hex"
    "sort"
    "strconv"
    "strings"

    ast "gobra-direct/ast/frontend"
    "gobra-direct/frontend"
    "gobra-direct/frontend/info"
    "gobra-direct/frontend/info/implementation"
    "gobra-direct/util"
)

// Scala's actual ordinary Object identity hash is implementation-defined.
// Reuse the concrete TypeInfoImpl's one legal process-stable owner hash
// under this selected cache generation's authority, plus the same AST
// product hash domain for every original package in this generation.
// No JVM numeric hash identity or HashMap traversal-order claim follows.
type scopedTypeInfoSourceCacheKeyDomain struct {
    packageHash *ast.SourceNameManagerKeyHashDomain
    generation *info.ScopedTypeInfoGenerationID
}
func newScopedTypeInfoSourceCacheKeyDomain(id *info.ScopedTypeInfoGenerationID) *scopedTypeInfoSourceCacheKeyDomain {
    return &scopedTypeInfoSourceCacheKeyDomain{
        packageHash:ast.NewSourceNameManagerKeyHashDomain(),
        generation:id,
    }
}
func scopedSourceCacheImportHash(key frontend.AbstractImport) (uint32,bool) {
    switch key:=key.(type) {
    case frontend.BuiltInImport:
        return util.ScalaCaseClassValueHash("BuiltInImport")
    case frontend.RegularImport:
        name,ok:=util.ScalaUTF16StringHash(key.ImportPath)
        if !ok{return 0,false}
        return util.ScalaCaseClassValueHash("RegularImport",name)
    default:return 0,false
    }
}
func (d *scopedTypeInfoSourceCacheKeyDomain) ownerHash(dep info.ExternalTypeInfo) (uint32,bool) {
    // TypeInfoImpl is an ordinary class; neither its source class nor
    // implemented Gobra traits override hashCode. Use only the actual
    // retained concrete owner, not a pointer to a dynamic interface or
    // a public forwarding wrapper. Generation admission occurs before
    // cache lookup in getTypeInfo.
    owner,ok:=dep.(*implementation.TypeInfoImpl)
    if !ok||owner==nil{return 0,false}
    return owner.ScopedSourceIdentityHash(d.generation)
}
func scopedSourceCacheTypeBoundsHash(b util.TypeBounds) (uint32,bool) {
    fields:=[]util.IntegerKind{
        b.Int,b.Int8,b.Int16,b.Int32,b.Int64,
        b.UInt,b.UInt8,b.UInt16,b.UInt32,b.UInt64,b.UIntPtr,
        b.UntypedConst,b.Byte,b.Rune,
    }
    hashes:=make([]uint32,0,len(fields))
    for _,field:=range fields{
        h,known:=util.ScalaIntegerKindValueHash(field)
        if !known{return 0,false}
        hashes=append(hashes,h)
    }
    return util.ScalaCaseClassValueHash("TypeBounds",hashes...)
}
func scopedSourceCacheIntString(h uint32) string {
    return strconv.FormatInt(int64(int32(h)),10)
}
func scopedSourceCacheBoolString(b bool) string {
    if b{return "1"}
    return "0"
}

func (d *scopedTypeInfoSourceCacheKeyDomain) getCacheKey(pkg *ast.PPackage,
    deps map[frontend.AbstractImport]info.ExternalTypeInfo,order []frontend.AbstractImport,
    main bool, config frontend.Config,
) (string,bool) {
    if d==nil||d.packageHash==nil||pkg==nil{return "",false}
    pkgHash,known:=d.packageHash.Hash(pkg)
    if !known{return "",false}
    // Source .toVector.map: use actual complete successful partition order
    // supplied by CheckSources, never Go map iteration. Its currently
    // admitted domain is compact; this routine imposes no new cap.
    pairs:=make([]string,0,len(order))
    for _,key:=range order {
        keyHash,ok:=scopedSourceCacheImportHash(key)
        if !ok{return "",false}
        depHash,ok:=d.ownerHash(deps[key])
        if !ok{return "",false}
        pairs=append(pairs,scopedSourceCacheIntString(keyHash)+scopedSourceCacheIntString(depHash))
    }
    // All strings here are signed decimal ASCII, so Go byte comparison
    // is exactly source java.lang.String lexicographic ordering.
    sort.Strings(pairs)
    dependentKey:=strings.Join(pairs,"")
    mainKey:=scopedSourceCacheBoolString(main)
    boundsHash,known:=scopedSourceCacheTypeBoundsHash(config.TypeBounds())
    if !known{return "",false}
    configKey:=scopedSourceCacheIntString(boundsHash)+scopedSourceCacheBoolString(config.Int32bit)
    key:=scopedSourceCacheIntString(pkgHash)+dependentKey+mainKey+configKey
    // Info.scala's cache identifier is the MD5 digest of these ASCII
    // bytes, not a security credential or a structural-key extension.
    digest:=md5.Sum([]byte(key))
    return hex.EncodeToString(digest[:]),true
}
