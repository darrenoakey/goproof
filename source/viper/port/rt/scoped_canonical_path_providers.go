// Dormant JDK jdk-21+35 ZipPath.hashCode/equals and mixed UnixPath/ZipPath
// source contract. This deliberately admits only known normalized ASCII bytes.
package rt

func sourceZipPathASCIIAdmitted(path *Path) bool {
    if path==nil||path.fs==nil||pathNorm(path.p)!=path.p{return false}
    for i:=0;i<len(path.p);i++{
        c:=path.p[i]
        if c==0||c>0x7f||c=='\\'{return false}
    }
    return true
}

func SourceCanonicalPathHash(path *Path) (uint32,bool) {
    if path==nil{return 0,false}
    if path.fs==nil{return SourceDefaultUnixPathHash(path)}
    if !sourceZipPathASCIIAdmitted(path){return 0,false}
    // ZipPath uses Arrays.hashCode(byte[]), initial 1 and signed Java byte
    // addition with wrapping 32-bit arithmetic; admitted ASCII is nonnegative.
    var h uint32=1
    for i:=0;i<len(path.p);i++{h=31*h+uint32(path.p[i])}
    return h,true
}

func SourceCanonicalPathEqual(left,right *Path) (bool,bool) {
    if left==nil||right==nil{return false,false}
    if left.fs==nil&&right.fs==nil{return SourceDefaultUnixPathEqual(left,right)}
    if left.fs!=nil&&right.fs!=nil{
        if !sourceZipPathASCIIAdmitted(left)||!sourceZipPathASCIIAdmitted(right){return false,false}
        // Unequal normalized path bytes cannot compare equal for any provider
        // instance. Equal bytes also require the same retained source zfs.
        if left.p!=right.p{return false,true}
        if left.fs==right.fs{return true,true}
        // Native archive registry keys are normalized, while source registry
        // keys are real paths. Distinct pointers do not prove distinct source
        // archive instances until that independent identity contract is ported.
        return false,false
    }
    defaultPath,zipPath:=left,right
    if left.fs!=nil{defaultPath,zipPath=right,left}
    if _,known:=SourceDefaultUnixPathEqual(defaultPath,defaultPath);!known||!sourceZipPathASCIIAdmitted(zipPath){return false,false}
    // These are different source provider classes; both equals methods reject
    // the other class, irrespective of the hash or lexical path bytes.
    return false,true
}
