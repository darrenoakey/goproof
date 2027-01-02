// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silicon src/main/scala/Utils.scala, utils.ast.sourceLineColumn only.
package silicon

import (
 "fmt"

 "gobra-direct/viper/rt"
 "gobra-direct/viper/silver"
)

func SourceLineColumn(node interface{silver.Node;silver.Positioned})string{
 if node==nil{panic(&rt.Throwable{Name:"java.lang.NullPointerException"})}
 if pos, ok:=node.Pos().(silver.HasLineColumn); ok{
  return fmt.Sprintf("%d:%d",int32(pos.Line()),int32(pos.Column()))
 }
 pos:=node.Pos()
 if pos==nil{panic(&rt.Throwable{Name:"java.lang.NullPointerException"})}
 return rt.Str(pos)
}
