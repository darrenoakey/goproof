// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala803–817 Set.toSeq, immutable Seq.from/List.from.
package silver
import("gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/sourcewriterlist")
func sourceChopperSetToList[A any](s scalachamp.Set[A])(sourcewriterlist.List[A],bool){
 var no sourcewriterlist.List[A];if !s.Valid(){return no,false};if s.Len()==0{return sourcewriterlist.Nil[A](),true}
 // List.from non-List source: actual iterator, hasNext followed by
 // next's own independent hasNext, fresh positive cons, Nil on empty.
 it,k:=scalachamp.NewSourceSetIterator(s);if !k{return no,false}
 return sourcewriterlist.FromIteratorQualified(func()(A,bool,bool){var zero A;more,k:=it.HasNext();if !k||!more{return zero,false,k};v,k:=it.Next();return v,k,k})
}
