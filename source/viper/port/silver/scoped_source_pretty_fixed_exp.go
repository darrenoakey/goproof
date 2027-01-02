// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2019 ETH Zurich.
// PrettyPrinter.scala786–823/848–912 original selected fixed
// expression branches before generic PrettyBinaryExpression.
package silver
// Actual FastPrettyPrinter object overrides base indent 4.
const sourcePrettyDefaultIndent int32 = 2
func sourcePrettyInfixWord(left Exp,word string,right Exp,show sourcePrettyExpCallback)(*sourcePrettyDoc,bool){
    l,k:=show(left);if !k{return nil,false}
    first:=sourcePrettySpaced(l,sourcePrettyText(word))
    r,k:=show(right);if !k{return nil,false}
    return sourcePrettyGroup(sourcePrettyParens(sourcePrettyBreak(first,r))),true
}
func sourcePrettyFixedExp(e Exp,show sourcePrettyExpCallback)(*sourcePrettyDoc,bool,bool){
    switch x:=e.(type){
    case *Unfolding:
        acc,body:=x.Acc(),x.Body()
        first:=sourcePrettyText("unfolding")
        a,k:=show(acc);if !k{return nil,true,false}
        left:=sourcePrettySpaced(sourcePrettySpaced(first,sourcePrettyNest(sourcePrettyDefaultIndent,a)),sourcePrettyText("in"))
        line:=sourcePrettyLine(" ")
        b,k:=show(body);if !k{return nil,true,false}
        return sourcePrettyGroup(sourcePrettyParens(sourcePrettyConcat(left,sourcePrettyNest(sourcePrettyDefaultIndent,sourcePrettyConcat(line,b))))),true,true
    case *Applying:
        wand,body:=x.Wand(),x.Body()
        first:=sourcePrettyText("applying")
        a,k:=show(wand);if !k{return nil,true,false}
        left:=sourcePrettySpaced(sourcePrettySpaced(first,sourcePrettyNest(sourcePrettyDefaultIndent,a)),sourcePrettyText("in"))
        line:=sourcePrettyLine(" ")
        b,k:=show(body);if !k{return nil,true,false}
        return sourcePrettyParens(sourcePrettyConcat(left,sourcePrettyNest(sourcePrettyDefaultIndent,sourcePrettyConcat(line,b)))),true,true
    case *Asserting:
        ass,body:=x.A(),x.Body()
        first:=sourcePrettyText("asserting")
        a,k:=show(ass);if !k{return nil,true,false}
        left:=sourcePrettySpaced(sourcePrettySpaced(first,sourcePrettyNest(sourcePrettyDefaultIndent,sourcePrettyParens(a))),sourcePrettyText("in"))
        line:=sourcePrettyLine(" ")
        b,k:=show(body);if !k{return nil,true,false}
        return sourcePrettyParens(sourcePrettyConcat(left,sourcePrettyNest(sourcePrettyDefaultIndent,sourcePrettyConcat(line,b)))),true,true
    case *Let:
        variable,actual,body:=x.Variable(),x.Exp(),x.Body()
        if variable==nil||variable.Self()!=variable{return nil,true,false}
        prefix:=sourcePrettySpaced(sourcePrettySpaced(sourcePrettyText("let"),sourcePrettyText(variable.Name())),sourcePrettyText("=="))
        line:=sourcePrettyLine(" ")
        v,k:=show(actual);if !k{return nil,true,false}
        left:=sourcePrettySpaced(sourcePrettyConcat(prefix,sourcePrettyNest(sourcePrettyDefaultIndent,sourcePrettyConcat(line,sourcePrettyParens(v)))),sourcePrettyText("in"))
        line=sourcePrettyLine(" ")
        b,k:=show(body);if !k{return nil,true,false}
        return sourcePrettyParens(sourcePrettyConcat(left,sourcePrettyNest(sourcePrettyDefaultIndent,sourcePrettyConcat(line,b)))),true,true
    case *CondExp:
        cond,thn,els:=x.Cond(),x.Thn(),x.Els()
        c,k:=show(cond);if !k{return nil,true,false}
        prefix:=sourcePrettySpaced(c,sourcePrettyText("?"))
        line:=sourcePrettyLine(" ")
        t,k:=show(thn);if !k{return nil,true,false}
        left:=sourcePrettySpaced(sourcePrettyConcat(line,t),sourcePrettyText(":"))
        f,k:=show(els);if !k{return nil,true,false}
        return sourcePrettyGroup(sourcePrettyParens(sourcePrettyConcat(prefix,sourcePrettyNest(sourcePrettyDefaultIndent,sourcePrettyBreak(left,f))))),true,true
    case *InhaleExhaleExp:
        in,ex:=x.In(),x.Ex()
        a,k:=show(in);if !k{return nil,true,false}
        left:=sourcePrettyConcat(a,sourcePrettyChar(','))
        b,k:=show(ex);if !k{return nil,true,false}
        return sourcePrettyGroup(sourcePrettyBrackets(sourcePrettyBreak(left,b))),true,true
    case *RangeSeq:
        low,high:=x.Low(),x.High()
        prefix:=sourcePrettyText("[")
        a,k:=show(low);if !k{return nil,true,false}
        left:=sourcePrettyConcat(sourcePrettyConcat(prefix,a),sourcePrettyText(".."))
        b,k:=show(high);if !k{return nil,true,false}
        return sourcePrettyConcat(sourcePrettyConcat(left,b),sourcePrettyText(")")),true,true
    case *SeqIndex:
        seq,idx:=x.S(),x.Idx()
        var a *sourcePrettyDoc
        var k bool
        if op,ok:=seq.(PrettyOperatorExpression);ok{a,k=sourcePrettyBracket(op,x,LeftAssociative,show)}else{
            // Original second unguarded extractor after first typed arm.
            seq,idx=x.S(),x.Idx()
            a,k=show(seq)
        }
        if !k{return nil,true,false}
        b,k:=show(idx);if !k{return nil,true,false}
        return sourcePrettyConcat(a,sourcePrettyBrackets(b)),true,true
    case *SeqLength:
        d,k:=show(x.S());if !k{return nil,true,false}
        return sourcePrettySurround(d,sourcePrettyChar('|')),true,true
    case *SeqContains:
        elem,seq:=x.Elem(),x.S()
        d,k:=sourcePrettyInfixWord(elem,"in",seq,show);return d,true,k
    case *SeqUpdate:
        seq,idx,elem:=x.S(),x.Idx(),x.Elem()
        a,k:=show(seq);if !k{return nil,true,false}
        b,k:=show(idx);if !k{return nil,true,false}
        left:=sourcePrettySpaced(b,sourcePrettyText(":="))
        c,k:=show(elem);if !k{return nil,true,false}
        return sourcePrettyConcat(a,sourcePrettyGroup(sourcePrettyBrackets(sourcePrettyBreak(left,c)))),true,true
    case *AnySetUnion:
        left,right:=x.Left(),x.Right()
        d,k:=sourcePrettyInfixWord(left,"union",right,show);return d,true,k
    case *AnySetIntersection:
        left,right:=x.Left(),x.Right()
        d,k:=sourcePrettyInfixWord(left,"intersection",right,show);return d,true,k
    case *AnySetSubset:
        left,right:=x.Left(),x.Right()
        d,k:=sourcePrettyInfixWord(left,"subset",right,show);return d,true,k
    case *AnySetMinus:
        left,right:=x.Left(),x.Right()
        d,k:=sourcePrettyInfixWord(left,"setminus",right,show);return d,true,k
    case *AnySetContains:
        elem,set:=x.Elem(),x.S()
        d,k:=sourcePrettyInfixWord(elem,"in",set,show);return d,true,k
    case *AnySetCardinality:
        d,k:=show(x.S());if !k{return nil,true,false}
        return sourcePrettySurround(d,sourcePrettyChar('|')),true,true
    case *MapLookup:
        base,key:=x.Base(),x.Key()
        a,k:=show(base);if !k{return nil,true,false}
        b,k:=show(key);if !k{return nil,true,false}
        return sourcePrettyConcat(a,sourcePrettyBrackets(b)),true,true
    case *MapContains:
        key,base:=x.Key(),x.Base()
        d,k:=sourcePrettyInfixWord(key,"in",base,show);return d,true,k
    case *MapCardinality:
        d,k:=show(x.Base());if !k{return nil,true,false}
        return sourcePrettySurround(d,sourcePrettyChar('|')),true,true
    case *MapUpdate:
        base,key,value:=x.Base(),x.Key(),x.Value()
        a,k:=show(base);if !k{return nil,true,false}
        b,k:=show(key);if !k{return nil,true,false}
        left:=sourcePrettySpaced(b,sourcePrettyText(":="))
        c,k:=show(value);if !k{return nil,true,false}
        return sourcePrettyConcat(a,sourcePrettyGroup(sourcePrettyBrackets(sourcePrettyBreak(left,c)))),true,true
    case *MapDomain:
        base:=x.Base();prefix:=sourcePrettyText("domain")
        d,k:=show(base);if !k{return nil,true,false}
        return sourcePrettyConcat(prefix,sourcePrettyParens(d)),true,true
    case *MapRange:
        base:=x.Base();prefix:=sourcePrettyText("range")
        d,k:=show(base);if !k{return nil,true,false}
        return sourcePrettyConcat(prefix,sourcePrettyParens(d)),true,true
    default:return nil,false,true
    }
}
