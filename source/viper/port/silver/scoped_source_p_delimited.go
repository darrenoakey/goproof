// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2023 ETH Zurich.
// Original FastParser.scala104–110 and ParseAstKeyword.scala54–65.
// Actual source parser comma delimited nontrailing source List/Option
// and fresh Tuple2 occurrences. Native parser engine and position held.
package silver
import(
 "reflect"
 "gobra-direct/viper/deps/fastparse"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/rt"
)
type sourcePDelimitedPair[T,D any]struct{delimiter D;term T}
type sourcePDelimitedOwner[T,D any]struct{
 self *PDelimited[T,D]
 first sourceoption.Option[T]
 inner sourcewriterlist.List[*sourcePDelimitedPair[T,D]]
 end sourceoption.Option[D]
 toSeq sourcewriterlist.List[T] // same original lazy lock
}
func sourcePDelimitedRef[A any](a,b A)bool{
 x,y:=reflect.ValueOf(a),reflect.ValueOf(b)
 if !x.IsValid()||!y.IsValid()||x.Kind()!=reflect.Pointer||y.Kind()!=reflect.Pointer||x.Type()!=y.Type()||x.IsNil()||y.IsNil()||x.Pointer()!=y.Pointer(){return false}
 // Selected actual parsed PNode references, or original ND wrapper
 // whose concrete selected construction will be admitted separately.
 if nd,ok:=any(a).(*ND[rt.Option[*PReserved]]);ok{return sourceParserNDKnown(nd)}
 n,ok:=any(a).(PNode);return ok&&n.Self()==n
}
func sourceParserOption[A any](v rt.Option[A])sourceoption.Option[A]{
 if v.IsEmpty(){return sourceoption.None[A]()}
 return sourceoption.Some(v.Get())
}
func sourcePDelimitedProjection[A any](v sourceoption.Option[A])rt.Option[A]{
 if v.IsEmpty(){return rt.None[A]()}
 return rt.Some(v.Get())
}
func sourcePDelimitedOptionMatches[A any](a rt.Option[A],b sourceoption.Option[A])bool{
 return b.Known()&&a.IsEmpty()==b.IsEmpty()&&(a.IsEmpty()||sourcePDelimitedRef(a.Get(),b.Get()))
}
func sourcePDelimitedFields[T,D any](x *PDelimited[T,D])(*sourcePDelimitedOwner[T,D],bool){
 if x==nil||x.Self()!=x||x.sourceDelimited==nil{return nil,false}
 o:=x.sourceDelimited;if o.self!=x||!o.inner.Known()||!sourcePDelimitedOptionMatches(x.first,o.first)||!sourcePDelimitedOptionMatches(x.end,o.end){return nil,false}
 i:=0;known:=true
 o.inner.Each(func(v *sourcePDelimitedPair[T,D]){
    if i>=len(x.inner)||v==nil||!sourcePDelimitedRef(v.term,x.inner[i].F2)||!sourcePDelimitedRef(v.delimiter,x.inner[i].F1){known=false}
    i++
 })
 return o,known&&i==len(x.inner)
}
func newSourcePDelimited[T,D any](first sourceoption.Option[T],inner sourcewriterlist.List[*sourcePDelimitedPair[T,D]],end sourceoption.Option[D],pos Pos)*PDelimited[T,D]{
 var values []rt.Tuple2[D,T]
 inner.Each(func(v *sourcePDelimitedPair[T,D]){values=append(values,rt.T2(v.delimiter,v.term))})
 x:=NewPDelimited(sourcePDelimitedProjection(first),values,sourcePDelimitedProjection(end),pos)
 x.sourceDelimited=&sourcePDelimitedOwner[T,D]{self:x,first:first,inner:inner,end:end}
 if _,known:=sourcePDelimitedFields(x);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source PDelimited fields"})}
 return x
}
func sourcePDelimitedToSeq[T,D any](x *PDelimited[T,D])(sourcewriterlist.List[T],bool){
 var no sourcewriterlist.List[T]
 o,known:=sourcePDelimitedFields(x);if !known{return no,false}
 _,known=x.toSeq.GetQualified(func()([]T,bool){
    // first.map(_ +: inner.map(_._2)).getOrElse(Nil)
    mapped:=sourceoption.None[sourcewriterlist.List[T]]()
    if o.first.IsDefined(){
        first:=o.first.Get()
        tail:=sourcewriterlist.Map(o.inner,func(v *sourcePDelimitedPair[T,D])T{return v.term})
        mapped=sourceoption.Some(sourcewriterlist.Cons(first,tail))
    }
    if mapped.IsEmpty(){o.toSeq=sourcewriterlist.Nil[T]()}else{o.toSeq=mapped.Get()}
    return o.toSeq.Values(),true
 },func(native []T)bool{
    if !o.toSeq.Known(){return false}
    i:=0;known:=true;o.toSeq.Each(func(v T){if i>=len(native)||!sourcePDelimitedRef(v,native[i]){known=false};i++})
    return known&&i==len(native)
 })
 if !known{return no,false};return o.toSeq,true
}
func sourceParserDelimited[T,D any](p func()fastparse.P[T],sep func()fastparse.P[D],min,max,exactly int,lineCol *LineCol,file *rt.Path)fastparse.P[*PDelimited[T,D]]{
 return NewPositionParsing(func()fastparse.P[PosFunc[*PDelimited[T,D]]]{
    return fastparse.Def("delimited",func()fastparse.P[PosFunc[*PDelimited[T,D]]]{
        firstOpt:=fastparse.Opt(fpLw(fastparse.Cut(fpLeft(fastparse.Seq2(p(),fastparse.Pass)))))
        first:=fastparse.Filter(fastparse.Map(firstOpt,sourceParserOption[T]),func(v sourceoption.Option[T])bool{
            return v.IsEmpty()&&min<=0&&exactly<=0||v.IsDefined()&&max>0&&exactly!=0
        })
        opts:=fastparse.RepOpts{Min:min-1,Max:max-1,Exactly:exactly-1};if min==0{opts.Min=0};if exactly==-1{opts.Exactly=-1}
        pair:=fastparse.Map(fpLw(fastparse.Seq2(sep(),p())),func(t rt.Tuple2[D,T])*sourcePDelimitedPair[T,D]{return &sourcePDelimitedPair[T,D]{t.F1,t.F2}})
        others:=fastparse.SourceRepListOf(pair,opts)
        both:=fastparse.Filter(fastparse.Seq2NW(first,others),func(t rt.Tuple2[sourceoption.Option[T],sourcewriterlist.List[*sourcePDelimitedPair[T,D]]])bool{return t.F1.IsDefined()||t.F2.IsEmpty()})
        return fastparse.Map(both,func(t rt.Tuple2[sourceoption.Option[T],sourcewriterlist.List[*sourcePDelimitedPair[T,D]]])PosFunc[*PDelimited[T,D]]{
            end:=sourceoption.None[D]()
            return func(pos Pos)*PDelimited[T,D]{return newSourcePDelimited(t.F1,t.F2,end,pos)}
        })
    })
 }).Pos(lineCol,file)
}

// Original ND wrapper stores the actual previously produced Option
// occurrence; its native projected value is not a source Option token.
type sourceParserND struct{self *ND[rt.Option[*PReserved]];value sourceoption.Option[*PReserved]}
func sourceParserNDKnown(x *ND[rt.Option[*PReserved]])bool{
 return x!=nil&&x.sourceDelimiter!=nil&&x.sourceDelimiter.self==x&&sourcePDelimitedOptionMatches(x.t,x.sourceDelimiter.value)
}
func newSourceParserND(value sourceoption.Option[*PReserved])*ND[rt.Option[*PReserved]]{
 x:=NewND(sourcePDelimitedProjection(value));x.sourceDelimiter=&sourceParserND{x,value}
 if !sourceParserNDKnown(x){panic(SourceAnnotationInfoUnavailable{Stage:"actual source parser ND"})}
 return x
}
type sourceParserTrailingPair[T any]struct{term T;end sourceoption.Option[*PReserved]}
func sourceParserSemiDelimited[T any](p func()fastparse.P[T],sep func()fastparse.P[*PReserved],lineCol *LineCol,file *rt.Path)fastparse.P[*PDelimited[T,*ND[rt.Option[*PReserved]]]]{
 return NewPositionParsing(func()fastparse.P[PosFunc[*PDelimited[T,*ND[rt.Option[*PReserved]]]]]{
    return fastparse.Def("delimitedTrailing",func()fastparse.P[PosFunc[*PDelimited[T,*ND[rt.Option[*PReserved]]]]]{
        item:=fastparse.Map(fastparse.Seq2NW(fpLw(p()),fastparse.Cut(fastparse.Opt(fpLw(sep())))),func(t rt.Tuple2[T,rt.Option[*PReserved]])*sourceParserTrailingPair[T]{
            return &sourceParserTrailingPair[T]{t.F1,sourceParserOption(t.F2)}
        })
        repeated:=fastparse.SourceRepListOf(item,fastparse.RepOpts{Min:0,Max:fastparse.MaxRep,Exactly:-1,NoWS:true})
        return fastparse.Map(repeated,func(seq sourcewriterlist.List[*sourceParserTrailingPair[T]])PosFunc[*PDelimited[T,*ND[rt.Option[*PReserved]]]]{
            // Actual val (ts,us)=seq.unzip; val usm=us.map(map).
            unzipped:=sourcewriterlist.Unzip(seq,func(pair *sourceParserTrailingPair[T])(T,sourceoption.Option[*PReserved]){return pair.term,pair.end})
            ts,us:=unzipped.First(),unzipped.Second()
            usm:=sourcewriterlist.Map(us,newSourceParserND)
            // Actual three independent constructor arguments.
            first:=sourcewriterlist.HeadOption(ts)
            tail:=sourcewriterlist.DropOne(ts)
            inner:=sourcewriterlist.ZipWith(usm,tail,func(d *ND[rt.Option[*PReserved]],v T)*sourcePDelimitedPair[T,*ND[rt.Option[*PReserved]]]{return &sourcePDelimitedPair[T,*ND[rt.Option[*PReserved]]]{d,v}})
            end:=sourcewriterlist.LastOption(usm)
            return func(pos Pos)*PDelimited[T,*ND[rt.Option[*PReserved]]]{return newSourcePDelimited(first,inner,end,pos)}
        })
    })
 }).Pos(lineCol,file)
}
