// Dormant source contract for OpenJDK jdk-21+35 UnixPath.hashCode.
// The normalized default Unix ASCII admission is shared with the reviewed
// SourceDefaultUnixPathEqual contract. Unknown native bytes/providers are not hashed.
package rt

func SourceDefaultUnixPathHash(path *Path) (uint32, bool) {
    if equal, known := SourceDefaultUnixPathEqual(path,path); !known || !equal {
        return 0,false
    }
    // Java int arithmetic wraps at 32 bits; the source hash uses the unsigned
    // native path bytes, not filesystem metadata or normalized absolute paths.
    var h uint32
    for i:=0;i<len(path.p);i++ {
        h=31*h+uint32(path.p[i])
    }
    return h,true
}
