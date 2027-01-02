// Selected Scala immutable.Seq.apply/List.from literal sites.
// Copyright EPFL and Lightbend, Inc. dba Akka; Apache License 2.0.
// The actual fixed source literal call site supplies already evaluated
// elements, in order. Not a constructor for inferred arbitrary provenance.
package sourcewriterlist
func Literal[A any](elements ...A)List[A]{
    var out listBuilder[A]
    for _,x:=range elements{out.add(x)}
    return out.finish()
}
