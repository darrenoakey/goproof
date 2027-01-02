// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// CommentRecord.scala selected original nonnull Retry text, retained
// State and exact assumptions owner, original independent String Lazies.
package silicon
import "gobra-direct/viper/silver"
type sourceCommentRecordOwner struct{self *CommentRecord;state *State;assumptions *sourceBuiltinOrderedSet[Term];comment string;simpleKnown,stringKnown bool}
func sourceCommentRecordKnown(x *CommentRecord)bool{
 if x==nil||x.Self()!=x||x.sourceComment==nil{return false};o:=x.sourceComment
 return o.self==x&&sourceConsolidationCommentKnown(o.state,o.comment)&&o.assumptions.known()&&x.state==o.state&&x.pcs==nil&&x.value==nil&&x.comment.IsEmpty()
}
func(x *CommentRecord)requireOrdinarySourceComment(){if x.sourceComment!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected CommentRecord raw data held"})}}
func sourceNewRetryCommentRecord(s *State,p *LayeredPathConditionStack)(*CommentRecord,bool){
 return sourceNewSelectedCommentRecord("Retry",s,p)
}
func sourceCommentRecordString(x *CommentRecord,full bool)(string,bool){
 if !sourceCommentRecordKnown(x){return "",false};o:=x.sourceComment
 if full{return x.toStringLazy.GetQualified(func()(string,bool){o.stringKnown=true;return "comment "+o.comment,true},func(v string)bool{return o.stringKnown&&v=="comment "+o.comment})}
 return x.toSimpleStr.GetQualified(func()(string,bool){o.simpleKnown=true;return o.comment,true},func(v string)bool{return o.simpleKnown&&v==o.comment})
}

// Technical selected original literal comment variants, no generated
// free-form logging or native State projection.
func sourceConsolidationCommentKnown(s *State,comment string)bool{
 if comment=="Retry"{return sourceMethodExecutionStateKnown(s)}
 return (comment=="state consolidation"||comment=="Round 0")&&(sourceMethodExecutionStateKnown(s)||sourceSpecificationStateKnown(s))
}
func sourceNewSelectedCommentRecord(comment string,s *State,p *LayeredPathConditionStack)(*CommentRecord,bool){
 if !sourceConsolidationCommentKnown(s,comment)||!sourcePathStackKnown(p){return nil,false}
 x:=&CommentRecord{};x.InitSymbolicRecordBase(x);x.state=s
 a:=p.sourceStack.allAssumptions;if !a.known(){return nil,false}
 x.sourceComment=&sourceCommentRecordOwner{self:x,state:s,assumptions:a,comment:comment}
 return x,sourceCommentRecordKnown(x)
}
