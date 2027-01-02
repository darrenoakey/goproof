// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2021 ETH Zurich.
// Pinned Gobra Rewritable.scala19–42; Program.scala401–404,
// 573–581,644–647,1051–1057. Scala v2.13.18 JavaMirrors.scala
// 238–241,367–384,423–431,567–574.
package internal

import "gobra-direct/reporting"

// Actual source create calls the primary constructor mirror with
// first-list children ++ Seq(info). For these 16 ordinary one-arg
// case classes the pinned Scala reflection factory uses
// JavaVanillaMethodMirror1: jinvokeraw passes ONLY args(0) and ignores
// the extra metadata argument. It is not an arity exception. When
// WithInfo selects creation, the first-list old argument is retained;
// WithChildren uses the already projected selected first-list argument.
// The original trailing info expression must still be evaluated before
// the actual constructor. Malformed reflection/exception wrapping and
// generic occurrence identity are separate residuals.
func recreateSourceOneList(n Node,trailingInfo func()reporting.ParserInfo)(Node,bool){
    if isNilNode(n){return nil,false}
    var primary func()Node
    switch x:=n.(type){
    case *FullPerm:primary=func()Node{return NewFullPerm(x.Info)}
    case *NoPerm:primary=func()Node{return NewNoPerm(x.Info)}
    case *WildcardPerm:primary=func()Node{return NewWildcardPerm(x.Info)}
    case *AssigneeVar:primary=func()Node{return NewAssigneeVar(x.Op)}
    case *AssigneePointer:primary=func()Node{return NewAssigneePointer(x.Op)}
    case *AssigneeField:primary=func()Node{return NewAssigneeField(x.Op)}
    case *AssigneeIndex:primary=func()Node{return NewAssigneeIndex(x.Op)}
    case *AccessiblePredicate:primary=func()Node{return NewAccessiblePredicate(x.Op)}
    case *AccessibleExprAccess:primary=func()Node{return NewAccessibleExprAccess(x.Op)}
    case *AccessibleAddress:primary=func()Node{return NewAccessibleAddress(x.Op)}
    case *AccessiblePredExpr:primary=func()Node{return NewAccessiblePredExpr(x.Op)}
    case *AddressableVar:primary=func()Node{return NewAddressableVar(x.Op)}
    case *AddressableGlobalVar:primary=func()Node{return NewAddressableGlobalVar(x.Op)}
    case *AddressablePointer:primary=func()Node{return NewAddressablePointer(x.Op)}
    case *AddressableField:primary=func()Node{return NewAddressableField(x.Op)}
    case *AddressableIndex:primary=func()Node{return NewAddressableIndex(x.Op)}
    default:return nil,false
    }
    _=trailingInfo()
    return primary(),true
}
