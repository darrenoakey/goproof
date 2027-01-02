// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Silicon.scala285–296 failureSortingCriterion position arm.
package silver
func ScopedSourceSiliconFailurePosition(e AbstractError)(int,int,bool){
 if e==nil{return 0,0,false};p:=e.Pos()
 if line,k:=p.(HasLineColumn);k{
    if s,k:=p.(*SourcePosition);k{if _,k:=sourceDiagnosticPositionFields(s);!k{return 0,0,false}}else if !sourceDiagnosticLineColumnKnown(line){return 0,0,false}
    a,c:=line.Line(),line.Column();return a,c,int(int32(a))==a&&int(int32(c))==c
 }
 if p==NoPosition{return -1,-1,true};return 0,0,false
}
