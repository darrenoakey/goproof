// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original Chopper.scala446–477 penaltyAndMerge.
package silver
import "gobra-direct/viper/deps/sourcewriterlist"
type sourceChopperScored[A any]struct{self *sourceChopperScored[A];node A;score int32}
func sourceNewChopperScored[A any](n A,score int32)*sourceChopperScored[A]{x:=&sourceChopperScored[A]{node:n,score:score};x.self=x;return x}
type sourceChopperPenalty[A any]struct{
 self *sourceChopperPenalty[A]
 penalty func(A)(int32,bool)
 mergePenalty func(int32,int32,int32)(int32,bool)
}
func sourceNewChopperPenalty[A any](p func(A)(int32,bool),m func(int32,int32,int32)(int32,bool))(*sourceChopperPenalty[A],bool){
 if p==nil||m==nil{return nil,false};x:=&sourceChopperPenalty[A]{penalty:p,mergePenalty:m};x.self=x;return x,true
}
func sourceChopperPenaltyKnown[A any](p *sourceChopperPenalty[A])bool{return p!=nil&&p.self==p&&p.penalty!=nil&&p.mergePenalty!=nil}
type sourceChopperPenaltyParts[A any]struct{left,right,shared int32;merged sourcewriterlist.List[*sourceChopperScored[A]]}
type sourceChopperPenaltyMerge[A any]struct{penalty int32;merged sourcewriterlist.List[*sourceChopperScored[A]]}
func sourceChopperScoredSum[A any](v sourcewriterlist.List[*sourceChopperScored[A]])(int32,bool){
 // Original complete List.map(_._2) then independent Int sum.
 scores,k:=sourcewriterlist.MapQualified(v,func(x *sourceChopperScored[A])(int32,bool){if x==nil||x.self!=x{return 0,false};return x.score,true});if !k{return 0,false}
 var sum int32
 scores.Each(func(i int32){sum+=i})
 return sum,true
}
func sourceChopperPenaltyAndMerge[A any](left,right sourcewriterlist.List[*sourceChopperScored[A]],penalty *sourceChopperPenalty[A],order *sourceChopperOrdering[A])(*sourceChopperPenaltyMerge[A],bool){
 if !left.Known()||!right.Known()||!sourceChopperPenaltyKnown(penalty)||order==nil||order.self!=order||order.compare==nil{return nil,false}
 l,r:=left,right
 var a,b,c int32
 acc:=sourcewriterlist.Nil[*sourceChopperScored[A]]()
 var parts *sourceChopperPenaltyParts[A]
 for{
    // Original tail-recursive go(l,r,a,b,c,acc) first case xs,Nil
    // even if both lists empty, then Nil,ys.
    if r.IsEmpty(){
       sum,k:=sourceChopperScoredSum(l);if !k{return nil,false}
       parts=&sourceChopperPenaltyParts[A]{a+sum,b,c,sourcewriterlist.Concat(sourcewriterlist.Reverse(acc),l)}
       break
    }
    if l.IsEmpty(){
       sum,k:=sourceChopperScoredSum(r);if !k{return nil,false}
       parts=&sourceChopperPenaltyParts[A]{a,b+sum,c,sourcewriterlist.Concat(sourcewriterlist.Reverse(acc),r)}
       break
    }
    x:=sourcewriterlist.Head(l)
    if x==nil||x.self!=x{return nil,false}
    xID,xScore:=x.node,x.score
    xs:=sourcewriterlist.DropOne(l)
    y:=sourcewriterlist.Head(r)
    if y==nil||y.self!=y{return nil,false}
    yID,yScore:=y.node,y.score
    ys:=sourcewriterlist.DropOne(r)
    comp,k:=order.compare(xID,yID);if !k{return nil,false}
    if comp==0{l,r=xs,ys;c+=xScore;acc=sourcewriterlist.Cons(sourceNewChopperScored(xID,xScore),acc)}else if comp<0{l=xs;a+=xScore;acc=sourcewriterlist.Cons(sourceNewChopperScored(xID,xScore),acc)}else{r=ys;b+=yScore;acc=sourcewriterlist.Cons(sourceNewChopperScored(yID,yScore),acc)}
 }
 p,k:=penalty.mergePenalty(parts.left,parts.right,parts.shared);if !k{return nil,false}
 return &sourceChopperPenaltyMerge[A]{p,parts.merged},true
}
