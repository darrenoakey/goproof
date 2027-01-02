// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Ast.scala375–378 actual source SourcePNodeInfo case-class occurrence,
// selected parsed PNode reference, canonical Nil comment and false cache.
package silver
func sourceNewParsedPNodeInfo(n PNode)(*SourcePNodeInfo,bool){
 if !sourcePDelimitedRef(n,n){return nil,false}
 x:=NewSourcePNodeInfo(n)
 x.sourcePNodeOwner=x;x.sourcePNodeSnapshot=n
 return x,sourceParsedPNodeInfoKnown(x)
}
func sourceParsedPNodeInfoKnown(x *SourcePNodeInfo)bool{
 return x!=nil&&x.sourcePNodeOwner==x&&sourcePDelimitedRef(x.sourcePNodeSnapshot,x.sourcePNode)&&!x.IsCached()&&len(x.Comment())==0
}
