// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// PrettyPrinter.scala282–388 actual String/char, concatenation,
// bracket helpers and family-preserving folddoc/ssep.
package silver
import(
    "strings"
    "unicode/utf8"
    "gobra-direct/viper/deps/sourcewriterlist"
    "gobra-direct/viper/deps/sourcewritervec"
)
func sourcePrettyConcat(dl,dr *sourcePrettyDoc)*sourcePrettyDoc{
    // Original ContOps.<> constructs a document with the original
    // right continuation demanded first at layout time.
    return &sourcePrettyDoc{apply:func(iw *sourcePrettyIW)func(sourcePrettyTree)sourcePrettyBounce{
        return func(c sourcePrettyTree)sourcePrettyBounce{
            return &sourcePrettyCall{func()sourcePrettyBounce{
                return sourcePrettyBounceFlatMap(dr.apply(iw)(c),func(t any)sourcePrettyBounce{
                    return sourcePrettyYieldIdentity(dl.apply(iw)(t.(sourcePrettyTree)))
                })
            }}
        }
    }}
}
func sourcePrettyChar(c byte)*sourcePrettyDoc{
    if c=='\n'{return sourcePrettyLine(" ")}
    if c>127{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PrettyPrinter Char"})}
    return sourcePrettyText(string(c))
}
func sourcePrettySpace()*sourcePrettyDoc{return sourcePrettyChar(' ')}
func sourcePrettySpaced(dl,dr *sourcePrettyDoc)*sourcePrettyDoc{
    return sourcePrettyConcat(sourcePrettyConcat(dl,sourcePrettySpace()),dr)
}
func sourcePrettyBreak(dl,dr *sourcePrettyDoc)*sourcePrettyDoc{
    // Original reference equality of canonical capture-free nil Doc.
    if dl==sourcePrettyNilDoc{return dr}
    if dr==sourcePrettyNilDoc{return dl}
    return sourcePrettyConcat(sourcePrettyConcat(dl,sourcePrettyLine(" ")),dr)
}
type sourcePrettySpanPair struct{xs,ys string}
func sourcePrettyString(s string)*sourcePrettyDoc{
    if !utf8.ValidString(s){panic(SourceAnnotationInfoUnavailable{Stage:"actual source PrettyPrinter String"})}
    if s==""{return sourcePrettyNilDoc}
    if s[0]=='\n'{
        line:=sourcePrettyLine(" ")
        return sourcePrettyConcat(line,sourcePrettyString(s[1:]))
    }
    i:=strings.IndexByte(s,'\n');if i<0{i=len(s)}
    // Original String.span creates actual Tuple2(xs,ys); original
    // text(xs) document before independent recursive string(ys).
    split:=&sourcePrettySpanPair{s[:i],s[i:]}
    left:=sourcePrettyText(split.xs)
    return sourcePrettyConcat(left,sourcePrettyString(split.ys))
}
func sourcePrettySurround(d,b *sourcePrettyDoc)*sourcePrettyDoc{
    return sourcePrettyConcat(sourcePrettyConcat(b,d),b)
}
func sourcePrettyParens(d *sourcePrettyDoc)*sourcePrettyDoc{
    return sourcePrettyConcat(sourcePrettyConcat(sourcePrettyChar('('),d),sourcePrettyChar(')'))
}
func sourcePrettyBraces(d *sourcePrettyDoc)*sourcePrettyDoc{
    return sourcePrettyConcat(sourcePrettyConcat(sourcePrettyChar('{'),d),sourcePrettyChar('}'))
}
func sourcePrettyBrackets(d *sourcePrettyDoc)*sourcePrettyDoc{
    return sourcePrettyConcat(sourcePrettyConcat(sourcePrettyChar('['),d),sourcePrettyChar(']'))
}
func sourcePrettyFoldDoc(ds SourceDomainSeq[*sourcePrettyDoc],f func(*sourcePrettyDoc,*sourcePrettyDoc)*sourcePrettyDoc)(*sourcePrettyDoc,bool){
    if !ds.known()||f==nil{return nil,false}
    if ds.list.Known(){
        if ds.list.IsEmpty(){return sourcePrettyNilDoc,true}
        tail:=sourcewriterlist.DropOne(ds.list)
        out:=sourcewriterlist.Head(ds.list)
        tail.Each(func(d *sourcePrettyDoc){out=f(out,d)})
        return out,true
    }
    if ds.vector.Len()==0{return sourcePrettyNilDoc,true}
    // Original tail receiver demanded before independent head.
    tail,k:=sourcewritervec.Tail(ds.vector);if !k{return nil,false}
    out:=ds.vector.At(0)
    for i:=0;i<tail.Len();i++{out=f(out,tail.At(i))}
    return out,true
}
func sourcePrettySSep(ds SourceDomainSeq[*sourcePrettyDoc],sep *sourcePrettyDoc)(*sourcePrettyDoc,bool){
    return sourcePrettyFoldDoc(ds,func(l,r *sourcePrettyDoc)*sourcePrettyDoc{
        return sourcePrettyConcat(sourcePrettyConcat(l,sep),r)
    })
}
func sourcePrettyLSep(ds SourceDomainSeq[*sourcePrettyDoc],sep *sourcePrettyDoc)(*sourcePrettyDoc,bool){
    if !ds.known(){return nil,false}
    if ds.list.Known()&&ds.list.IsEmpty()||ds.vector.Known()&&ds.vector.Len()==0{return sourcePrettyNilDoc,true}
    linebreak:=sourcePrettyLine("\n")
    rest,k:=sourcePrettyFoldDoc(ds,func(l,r *sourcePrettyDoc)*sourcePrettyDoc{
        return sourcePrettyBreak(sourcePrettyConcat(l,sep),r)
    });if !k{return nil,false}
    return sourcePrettyConcat(linebreak,rest),true
}
