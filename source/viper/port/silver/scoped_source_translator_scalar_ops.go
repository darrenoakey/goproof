// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2020 ETH Zurich.
// Translator.scala430–532 actual selected binary extractor, Tuple2
// after both goExp callbacks, and selected unary extractor.
package silver
type sourceTranslatedBinaryPair struct{left,right Exp}
func(x *Translator)sourceTranslateBinary(e PBinExp,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)Exp{
    if _,known:=sourceParserOpFields(e);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary parser owner"})}
    left,op,right:=e.Left(),e.Op(),e.Right()
    lval:=goExp(left)
    rval:=goExp(right)
    pair:=&sourceTranslatedBinaryPair{lval,rval}
    l,r:=pair.left,pair.right
		switch op.Rs() {
		case PlusObj:
			switch r.Typ() {
			case Int:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAdd(l, r, p, i, errT) })
			case Perm:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermAdd(l, r, p, i, errT) })
			}
			panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary operator type"})
		case PSymOp_MinusObj:
			switch r.Typ() {
			case Int:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewSub(l, r, p, i, errT) })
			case Perm:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermSub(l, r, p, i, errT) })
			}
			panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary operator type"})
		case MulObj:
			switch r.Typ() {
			case Int:
				switch l.Typ() {
				case Int:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMul(l, r, p, i, errT) })
				case Perm:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewIntPermMul(r, l, p, i, errT) })
				}
			case Perm:
				switch l.Typ() {
				case Int:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewIntPermMul(l, r, p, i, errT) })
				case Perm:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermMul(l, r, p, i, errT) })
				}
			}
			panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary operator type"})
		case DivObj:
			switch l.Typ() {
			case Perm:
				switch r.Typ() {
				case Int:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermDiv(l, r, p, i, errT) })
				case Perm:
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermPermDiv(l, r, p, i, errT) })
				}
				panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary operator type"})
			case Int:
				eq,k:=SourceTypeEqual(r.Typ(),Int);if !k||!eq{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Div right type"})}
                typ,k:=x.sourceTranslateType(e.Typ());if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Div result type"})}
                eq,k=SourceTypeEqual(typ,Int);if !k{panic(SourceAnnotationInfoUnavailable{Stage:"actual source Div result comparison"})}
                if eq {
					return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewDiv(l, r, p, i, errT) })
				}
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewFractionalPerm(l, r, p, i, errT) })
			}
			panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary operator type"})
		case ArithDiv:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewDiv(l, r, p, i, errT) })
		case ModObj:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMod(l, r, p, i, errT) })
		case Lt:
			switch l.Typ() {
			case Int:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewLtCmp(l, r, p, i, errT) })
			case Perm:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermLtCmp(l, r, p, i, errT) })
			}
			panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary operator type"})
		case Le:
			switch l.Typ() {
			case Int:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewLeCmp(l, r, p, i, errT) })
			case Perm:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermLeCmp(l, r, p, i, errT) })
			}
			panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary operator type"})
		case Gt:
			switch l.Typ() {
			case Int:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewGtCmp(l, r, p, i, errT) })
			case Perm:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermGtCmp(l, r, p, i, errT) })
			}
			panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary operator type"})
		case Ge:
			switch l.Typ() {
			case Int:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewGeCmp(l, r, p, i, errT) })
			case Perm:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermGeCmp(l, r, p, i, errT) })
			}
			panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary operator type"})
		case EqEq:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewEqCmp(l, r, p, i, errT) })
		case Ne:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewNeCmp(l, r, p, i, errT) })
		case ImpliesObj:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewImplies(l, r, p, i, errT) })
		case WandObj:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMagicWand(l, r, p, i, errT) })
		case Iff:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewEqCmp(l, r, p, i, errT) })
		case AndAnd:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnd(l, r, p, i, errT) })
		case OrOr:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewOr(l, r, p, i, errT) })
		case In:
			typ:=right.Typ()
            c,ok:=typ.(PGenericType);if !ok{panic(SourceAnnotationInfoUnavailable{Stage:"actual source In receiver type"})};if _,known:=sourceParserCollectionFields(c);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source In receiver owner"})}
            switch typ.(type) {
			case *PSeqType:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewSeqContains(l, r, p, i, errT) })
			case *PMapType:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMapContains(l, r, p, i, errT) })
			case *PSetType, *PMultisetType:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnySetContains(l, r, p, i, errT) })
			}
			panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary operator type"})
		case AppendObj:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewSeqAppend(l, r, p, i, errT) })
		case Subset:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnySetSubset(l, r, p, i, errT) })
		case Intersection:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnySetIntersection(l, r, p, i, errT) })
		case Union:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnySetUnion(l, r, p, i, errT) })
		case Setminus:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewAnySetMinus(l, r, p, i, errT) })
		}
		panic(SourceAnnotationInfoUnavailable{Stage:"actual source binary operator type"})
}
func sourceTranslateUnary(e *PUnExp,goExp func(PExp)Exp,meta func(func(Position,Info,ErrorTrafo)Exp)Exp)Exp{
    if _,known:=sourceParserOpFields(e);!known{panic(SourceAnnotationInfoUnavailable{Stage:"actual source unary parser owner"})}
    op,pe:=e.Op(),e.Exp()
    e2:=goExp(pe)
		switch op.Rs() {
		case Neg:
			switch e2.Typ() {
			case Int:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewMinus(e2, p, i, errT) })
			case Perm:
				return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewPermMinus(e2, p, i, errT) })
			}
			panic(SourceAnnotationInfoUnavailable{Stage:"actual source unary operator type"})
		case NotObj:
			return meta(func(p Position, i Info, errT ErrorTrafo) Exp { return NewNot(e2, p, i, errT) })
		}
		panic(SourceAnnotationInfoUnavailable{Stage:"actual source unary operator type"})
}
