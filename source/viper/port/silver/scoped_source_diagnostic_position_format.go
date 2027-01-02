// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// Original Position.scala20–78,148–154. Source UnixPath lower required.
package silver
import("strconv";"gobra-direct/viper/rt")
func sourcePositionInt(v int)(string,bool){
 if int(int32(v))!=v{return "",false}
 return strconv.FormatInt(int64(v),10),true
}
func sourcePositionLineCol(p HasLineColumn)(string,bool){
 if !sourceDiagnosticLineColumnKnown(p){return "",false}
 line,k:=sourcePositionInt(p.Line());if !k{return "",false}
 col,k:=sourcePositionInt(p.Column());if !k{return "",false}
 return line+"."+col,true
}
func sourcePositionFileComponent(p *SourcePosition)(string,bool){
 o,k:=sourceDiagnosticPositionFields(p);if !k{return "",false}
 if o.file==nil{return "",true}
 first,k:=rt.SourceUnixPathFileName(o.file);if !k{return "",false}
 if first==nil{return "",true}
 // Original file.getFileName is demanded anew after independent null
 // guard. Fresh result is not replaced by the first.
 second,k:=rt.SourceUnixPathFileName(o.file);if !k||second==nil{return "",false}
 v,k:=rt.SourceUnixPathString(second);if !k{return "",false};return v+"@",true
}
func sourceDiagnosticPositionString(p Position)(string,bool){
 switch x:=p.(type){
 case *NoPositionT:if x!=NoPosition{return "",false};return x.String(),true
 case *SourcePosition:
    o,k:=sourceDiagnosticPositionFields(x);if !k{return "",false}
    if o.end.IsDefined(){
       end:=o.end.Get()
       file,k:=sourcePositionFileComponent(x);if !k{return "",false}
       first,k:=sourcePositionLineCol(o.start);if !k{return "",false}
       last,k:=sourcePositionLineCol(end);if !k{return "",false}
       return file+first+"--"+last,true
    }
    file,k:=sourcePositionFileComponent(x);if !k{return "",false}
    first,k:=sourcePositionLineCol(o.start);if !k{return "",false}
    return file+first,true
 case *FilePosition:
    // Actual source FilePosition constructor selected by reciprocal
    // marked Path, original cache only and original raw vline/col.
    if x==nil||!rt.SourceDefaultUnixPathMarkedKnown(x.file){return "",false}
    return x.sourceString.GetQualified(func()(string,bool){
       n,k:=rt.SourceUnixPathFileName(x.file);if !k{return "",false}
       name:="null"
       if n!=nil{name,k=rt.SourceUnixPathString(n);if !k{return "",false}}
       line,k:=sourcePositionInt(x.vline);if !k{return "",false}
       col,k:=sourcePositionInt(x.col);if !k{return "",false}
       v:=name+"@"+line+"."+col;x.sourceQualifiedString=v;x.sourceQualifiedStringKnown=true;return v,true
    },func(v string)bool{return x.sourceQualifiedStringKnown&&x.sourceQualifiedString==v})
 }
 return "",false
}
