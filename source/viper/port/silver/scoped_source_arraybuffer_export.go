// Scala 2.13.18 ArrayBuffer selected source logical owner bridge.
package silver
type ScopedSourceArrayBuffer[A any]struct{self *ScopedSourceArrayBuffer[A];owner *sourceResolverBuffer[A]}
func ScopedSourceNewArrayBuffer[A any]()*ScopedSourceArrayBuffer[A]{b:=&ScopedSourceArrayBuffer[A]{owner:sourceResolverEmptyBuffer[A]()};b.self=b;return b}
func(b *ScopedSourceArrayBuffer[A])Known()bool{return b!=nil&&b.self==b&&b.owner.known()}
func(b *ScopedSourceArrayBuffer[A])Len()(int,bool){if !b.Known(){return 0,false};return b.owner.size,true}
func(b *ScopedSourceArrayBuffer[A])Foreach(f func(A)bool)bool{return b.Known()&&b.owner.foreach(f)}
func(b *ScopedSourceArrayBuffer[A])Clear()bool{return b.Known()&&b.owner.clear()}
