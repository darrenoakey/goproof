// Dormant source contract for Gobra's SourcePosition equality.
// OpenJDK UnixPath.java normalizeAndCheck/encode/compareTo/equals and
// MacOSXFileSystem.java normalizeNativePath: ASCII is unchanged by the
// platform's native normalization; no non-ASCII or ZipFS approximation.
package rt

// SourceDefaultUnixPathEqual admits only actual native default Unix Path
// values in the source's normalized, non-NUL ASCII subdomain. A distinct
// provider or unknown representation remains technical unknown.
func SourceDefaultUnixPathEqual(left,right *Path) (equal,known bool) {
    if left==nil||right==nil||left.fs!=nil||right.fs!=nil{return false,false}
    admitted:=func(path *Path)bool{
        if path.sourceUnix!=nil&&!SourceDefaultUnixPathMarkedKnown(path){return false}
        if pathNorm(path.p)!=path.p{return false}
        for i:=0;i<len(path.p);i++{
            if path.p[i]==0||path.p[i]>0x7f{return false}
        }
        return true
    }
    if !admitted(left)||!admitted(right){return false,false}
    // UnixPath.equals compares unsigned native bytes lexically for
    // equality, not real paths, inode identity or case folding.
    return left.p==right.p,true
}
