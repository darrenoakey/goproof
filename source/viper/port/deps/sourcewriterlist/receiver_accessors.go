// Selected source List logical primary accessors. Scala 2.13.18
// List.scala head/tail; EPFL/Lightbend Apache 2.0.
package sourcewriterlist
// Both receiver spellings delegate the existing reviewed lower,
// preserving the same retained cell and selected qualification.
func(v List[A])Head()A{return Head(v)}
func(v List[A])DropOne()List[A]{return DropOne(v)}
