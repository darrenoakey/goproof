// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Expression.scala60–66 Exp.toString and Ast.scala386–388 SimpleInfo.
// JDK21 selected Java regex \n\s* value semantics; physical matcher held.
package silver
import("strings";"unicode/utf8";"gobra-direct/viper/deps/sourcewriterlist")
type sourceSimpleInfoOwner struct{self *SimpleInfo;comment sourcewriterlist.List[string];cached bool}
func sourceNewSimpleInfo(v sourcewriterlist.List[string])(*SimpleInfo,bool){
 if !v.Known()||!sourcewriterlist.Forall(v,utf8.ValidString){return nil,false}
 x:=NewSimpleInfo(v.Values());x.sourceSimpleInfo=&sourceSimpleInfoOwner{x,v,false};return x,true
}
func sourceSimpleInfoComment(x *SimpleInfo)(sourcewriterlist.List[string],bool){
 var no sourcewriterlist.List[string]
 if x==nil||x.sourceSimpleInfo==nil{return no,false};o:=x.sourceSimpleInfo
 if o.self!=x||o.cached||!sourcePluginCommentProjectionMatches(o.comment,x.comment){return no,false};return o.comment,true
}
func sourceTerminationJavaRegexWhitespace(b byte)bool{return b==' '||b=='\t'||b=='\n'||b=='\r'||b=='\v'||b=='\f'}
func sourceTerminationFlattenExpLines(s string)(string,bool){
 if !utf8.ValidString(s){return "",false}
 // Java default \\s is ASCII whitespace; selected fixed regex matches
 // LF then greedy adjacent ASCII whitespace before its replacement.
 // Physical Pattern/Matcher and JVM String identity are not inferred.
 first:=strings.IndexByte(s,'\n');if first<0{return s,true}
 var out strings.Builder
 out.WriteString(s[:first])
 for i:=first;i<len(s);{
    if s[i]!='\n'{out.WriteByte(s[i]);i++;continue}
    out.WriteByte(' ');i++
    for i<len(s)&&sourceTerminationJavaRegexWhitespace(s[i]){i++}
 }
 return out.String(),true
}
func(b *expBase)sourceTerminationFormatString()(string,bool){
 x,k:=b.Self().(Exp);if !k||!sourcePureFunctionNodeOwned(x){return "",false}
 return b.toString.GetQualified(func()(string,bool){
    // Original super.toString FastPrettyPrinter.pretty, source actual
    // show(exp)=toParenDoc and default width75, then replaceAll.
    d,k:=sourcePrettyExpDoc(x,make(map[Exp]bool));if !k{return "",false}
    text,k:=sourceTerminationFlattenExpLines(sourcePrettyLayout(75,d));if !k{return "",false}
    b.sourceTerminationString=text;b.sourceTerminationStringKnown=true;return text,true
 },func(v string)bool{return b.sourceTerminationStringKnown&&b.sourceTerminationString==v})
}
func sourceTerminationExpString(e Exp)(string,bool){
 if !sourcePureFunctionNodeOwned(e){return "",false}
 owner,k:=e.(interface{sourceTerminationFormatString()(string,bool)});if !k{return "",false}
 return owner.sourceTerminationFormatString()
}
