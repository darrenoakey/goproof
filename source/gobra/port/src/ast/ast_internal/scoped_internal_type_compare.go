// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06: Program.scala:1363-1666,
// translator/Names.scala:55-91; Scala 2.13.18 StringOps.scala:1006.
// Dormant concrete source ordering for the interface implementation TreeSet.
package internal

import (
    "reflect"
    "strings"
    "unicode/utf16"
    "unicode/utf8"

    "gobra-direct/theory"
    "gobra-direct/util"
)

// SourceInternalTypeCompare is Type.compare, not structural equality or a
// comparison of pretty descriptions. Scala evaluates Names.serializeType
// on this before that; StringOps.compare is Java String.compareTo (the
// actual code-unit or length difference, not merely its sign).
// Source defaults with admitted diagnostic rendering raise the original
// Violation; unavailable native or diagnostic domains refuse technically.
func SourceInternalTypeCompare(left,right Type) (int,bool) {
    a,ok:=sourceInternalTypeText(left,make(map[Type]bool)); if !ok{return 0,false}
    b,ok:=sourceInternalTypeText(right,make(map[Type]bool)); if !ok{return 0,false}
    aa,bb:=utf16.Encode([]rune(a)),utf16.Encode([]rune(b))
    n:=len(aa); if len(bb)<n{n=len(bb)}
    for i:=0;i<n;i++ {if aa[i]!=bb[i]{return int(aa[i])-int(bb[i]),true}}
    return len(aa)-len(bb),true
}

// Type is sealed in source. Native typed nil, cycles and malformed text
// do not correspond to the admitted concrete immutable source operands.
func sourceInternalTypeText(t Type,active map[Type]bool)(string,bool) {
    if t==nil{return "",false}
    p:=reflect.ValueOf(t)
    if p.Kind()!=reflect.Pointer||p.IsNil(){return "",false}
    if active[t]{return "",false};active[t]=true;defer delete(active,t)
    addr:=func(s string,a theory.Addressability)(string,bool){return s+SerializeAddressability(a),true}
    text:=func(s string)(string,bool){return s,utf8.ValidString(s)}
    nested:=func(x Type)(string,bool){return sourceInternalTypeText(x,active)}
    list:=func(xs []Type)(string,bool){
        parts:=make([]string,0,len(xs))
        for _,x:=range xs {s,ok:=nested(x);if !ok{return "",false};parts=append(parts,s)}
        return strings.Join(parts,""),true
    }
    fields:=func(xs []*Field)(string,bool){
        parts:=make([]string,0,len(xs))
        for _,f:=range xs {
            if f==nil||!utf8.ValidString(f.Name){return "",false}
            value,ok:=nested(f.Typ);if !ok{return "",false}
            ghost:="a";if f.Ghost{ghost="g"}
            parts=append(parts,f.Name+"_"+value+"_"+ghost)
        }
        return "$"+strings.Join(parts,"_")+"$",true
    }
    unary:=func(x Type,tag string,a theory.Addressability)(string,bool){
        s,ok:=nested(x);if !ok{return "",false};return addr(tag+s,a)
    }
    mapping:=func(k,v Type,tag string,a theory.Addressability)(string,bool){
        ks,ok:=nested(k);if !ok{return "",false}
        vs,ok:=nested(v);if !ok{return "",false}
        return addr(tag+ks+"_"+vs+"_",a)
    }
    unsupported:=func(pretty string,a theory.Addressability)(string,bool){
        // These concrete source fallback messages have no nested Node
        // formatting. PrettyType appends its own addressability.pretty.
        util.Violation("cannot stringify type "+pretty+a.Pretty())
        panic("unreachable")
    }
    switch x:=t.(type){
    case *BoolT:return addr("Bool",x.Addressability)
    case *StringT:return addr("String",x.Addressability)
    case *IntT:
        kind,ok:=util.ScalaIntegerKindValueName(x.Kind);if !ok{return "",false}
        return addr("Int"+kind,x.Addressability)
    case *VoidT:
        if x!=VoidTSingleton{return "",false};return "",true
    case *PermissionT:return addr("Permission",x.Addressability)
    case *SortT:
        if x!=SortTSingleton{return "",false};return "Sort",true
    case *ArrayT:
        if x.Length==nil{return "",false}
        length:=x.Length.String();s,ok:=nested(x.Elems);if !ok{return "",false}
        return addr("Array"+length+s,x.Addressability)
    case *SliceT:return unary(x.Elems,"Slice",x.Addressability)
    case *MapT:return mapping(x.Keys,x.Values,"Map",x.Addressability)
    case *MathMapT:return mapping(x.Keys,x.Values,"Dict",x.Addressability)
    case *SequenceT:return unary(x.T,"Sequence",x.Addressability)
    case *SetT:return unary(x.T,"Set",x.Addressability)
    case *MultisetT:return unary(x.T,"Multiset",x.Addressability)
    case *OptionT:return unary(x.T,"Option",x.Addressability)
    case *DefinedT:
        name,ok:=text(x.Name);if !ok{return "",false};return addr("Defined"+name,x.Addressability)
    case *PointerT:return unary(x.T,"Pointer",x.Addressability)
    case *TupleT:
        s,ok:=list(x.Ts);if !ok{return "",false};return addr("Tuple$"+s+"$",x.Addressability)
    case *PredT:
        s,ok:=list(x.Args);if !ok{return "",false};return addr("Pred$"+s+"$",x.Addressability)
    case *StructT:
        s,ok:=fields(x.Fields.Values());if !ok{return "",false}
        // Names.scala ignores the outer StructT ghost flag; individual
        // field flags are still included. Not structural equality.
        return addr("Struct"+s,x.Addressability)
    case *FunctionT:
        args,ok:=list(x.Args);if !ok{return "",false}
        res,ok:=list(x.Res);if !ok{return "",false}
        return addr("Func$"+args+"$"+res+"$",x.Addressability)
    case *InterfaceT:
        name,ok:=text(x.Name);if !ok{return "",false};return addr("Interface"+name,x.Addressability)
    case *ChannelT:return unary(x.Elem,"Channel",x.Addressability)
    case *Float32T:return unsupported("float32",x.Addressability)
    case *Float64T:return unsupported("float64",x.Addressability)
    case *DomainT:
        name,ok:=text(x.Name);if !ok{return "",false};return unsupported("domain{ name is "+name+" }",x.Addressability)
    case *AdtT:
        name,ok:=text(x.Name);if !ok{return "",false};return unsupported("adt{ name is "+name+" }",x.Addressability)
    case *AdtClauseT:
        name,ok:=text(x.Name);if !ok{return "",false}
        // Source default computes PrettyType.toString, which uses
        // fields.mkString. On any nonempty field Vector this calls the
        // actual Node.formatted lazy value. DefaultPrettyPrinter clears
        // its shared positionStore, then showField records the source
        // origin and lays out "field" <> name <> ":" <+> showType(typ).
        // That retained lazy/position witness is not implemented here.
        // Refuse the diagnostic technically rather than inventing a
        // field string, source Violation message or comparator result.
        if len(x.Fields)!=0{return "",false}
        return unsupported(name+"{}",x.Addressability)
    default:return "",false
    }
}
