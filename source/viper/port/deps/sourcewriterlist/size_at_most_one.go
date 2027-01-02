// Scala 2.13.18 LinearSeq sizeCompare selected <= 1, no
// full length demand, Apache License 2.0.
package sourcewriterlist
func SizeAtMostOne[A any](v List[A])bool{
    if !v.Known(){panic(Unavailable{})}
    return v.head==nil||v.head.tail==nil
}
