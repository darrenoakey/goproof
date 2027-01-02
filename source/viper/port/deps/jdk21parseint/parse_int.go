/*
 * Copyright (c) 1994, 2023, Oracle and/or its affiliates. All rights reserved.
 * DO NOT ALTER OR REMOVE COPYRIGHT NOTICES OR THIS FILE HEADER.
 *
 * This code is free software; you can redistribute it and/or modify it
 * under the terms of the GNU General Public License version 2 only, as
 * published by the Free Software Foundation.  Oracle designates this
 * particular file as subject to the "Classpath" exception as provided
 * by Oracle in the LICENSE file that accompanied this code.
 *
 * This code is distributed in the hope that it will be useful, but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or
 * FITNESS FOR A PARTICULAR PURPOSE.  See the GNU General Public License
 * version 2 for more details (a copy is included in the LICENSE file that
 * accompanied this code).
 *
 * You should have received a copy of the GNU General Public License version
 * 2 along with this work; if not, write to the Free Software Foundation,
 * Inc., 51 Franklin St, Fifth Floor, Boston, MA 02110-1301 USA.
 *
 * Please contact Oracle, 500 Oracle Parkway, Redwood Shores, CA 94065 USA
 * or visit www.oracle.com if you need additional information or have any
 * questions.
 */

// Modified 2026-12-31: selected radix-10 Integer.parseInt translated to Go
// for non-null UTF-16 input; returns a typed success indication to caller.
// Source: OpenJDK21 jdk-21+35 890adb6410dab4606a4f26a942aed02fb2f55387
// src/java.base/share/classes/java/lang/Integer.java
// SHA256 92a6457c0a88e90a2c6589f6be556639d7a1c32b24bc41f0c6e49ae70f79d6ea.
// License incl. Classpath exception: ../../licenses/openjdk-21-LICENSE.txt.
// SPDX-License-Identifier: GPL-2.0-only WITH Classpath-exception-2.0
package jdk21parseint

import "gobra-direct/viper/deps/jdk21decimaldigit"

// The second parse is the actual Java Integer.parseInt selected by
// StringOps.toInt, reached only on the accepted nonnegative guard.
func Parse(chars []uint16)(int32,bool){
    if len(chars)==0{return 0,false}
    i:=0
    neg:=false
    limit:=int32(-2147483647)
    first:=chars[0]
    if first<'0'{
        if first=='-'{neg=true;limit= -2147483648}else if first!='+'{return 0,false}
        if len(chars)==1{return 0,false}
        i++
    }
    multmin:=limit/10
    var result int32
    for ;i<len(chars);i++{
        digit:=jdk21decimaldigit.Digit(chars[i])
        if digit<0||result<multmin{return 0,false}
        result*=10
        if result<limit+digit{return 0,false}
        result-=digit
    }
    if neg{return result,true}
    return -result,true
}

