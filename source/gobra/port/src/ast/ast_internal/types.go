// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: src/main/scala/viper/gobra/ast/internal/Program.scala at baa53cceb32035d0edf36bad9f132a92a16d8d06,
// the `sealed trait Type` and the PrettyType parameter expressions of the type classes.
// `sealed abstract class PrettyType(pretty: => String)` has a by-name parameter, i.e. a
// computed string per class; each Pretty method is the verbatim translation of the
// Scala argument. String() (PrettyType.toString = s"$pretty${addressability.pretty}") is
// generated in program.go and calls prettyValue.
package internal

import (
	"math/big"
	"strings"

	"gobra-direct/theory"
)

// Type mirrors `sealed trait Type extends Ordered[Type]`.
type Type interface {
	String() string
	// Addressability mirrors `def addressability: Addressability`.
	GetAddressability() theory.Addressability
	// EqualsWithoutMod returns whether this equals t without considering the addressability
	// modifier of the types.
	EqualsWithoutMod(t Type) bool
	WithAddressability(newAddressability theory.Addressability) Type
	// Compare mirrors `override def compare(that) = Names.serializeType(this).compare(Names.serializeType(that))`.
	// Names.serializeType is SerializeType in serialize_type.go.
	Compare(that Type) int
	// prettyValue is PrettyType's by-name `pretty`.
	prettyValue() string
	isType()
}

type typeMarker struct{}

func (typeMarker) isType() {}

// CompareType mirrors the trait body of Type.compare for any Type implementation.
func CompareType(x, that Type) int {
	return compareStrings(SerializeType(x), SerializeType(that))
}

func mkString[T any](xs []T, start, sep, end string, f func(T) string) string {
	parts := make([]string, len(xs))
	for i, x := range xs {
		parts[i] = f(x)
	}
	return start + strings.Join(parts, sep) + end
}

func typeString(t Type) string { return t.String() }

// prettyValue implementations, one per PrettyType class, in Program.scala order.

func (x *BoolT) prettyValue() string          { return x.Pretty }
func (x *IntT) prettyValue() string           { return x.Kind.Name() }                                              // PrettyType(kind.name)
func (x *Float32T) prettyValue() string       { return x.Pretty }
func (x *Float64T) prettyValue() string       { return x.Pretty }
func (x *StringT) prettyValue() string        { return x.Pretty }
func (x *VoidT) prettyValue() string          { return x.Pretty }
func (x *PermissionT) prettyValue() string    { return x.Pretty }
func (x *SortT) prettyValue() string          { return x.Pretty }
func (x *FunctionT) prettyValue() string { // PrettyType(f"func${args.mkString("(", ", ", ")")}${res.mkString("(", ", ", ")")}")
    if x.sourceTypeVectors!=nil{
        args,res,known:=x.ScopedSourceFunctionTypeVectors();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        return "func"+mkString(args.Values(),"(",", ",")",typeString)+mkString(res.Values(),"(",", ",")",typeString)
    }
	return "func" + mkString(x.Args, "(", ", ", ")", typeString) + mkString(x.Res, "(", ", ", ")", typeString)
}
func (x *ArrayT) prettyValue() string { // PrettyType(s"[$length]$elems")
	return "[" + x.Length.String() + "]" + x.Elems.String()
}
func (x *SliceT) prettyValue() string    { return "[]" + x.Elems.String() } // PrettyType(s"[]$elems")
func (x *MapT) prettyValue() string      { return "map[" + x.Keys.String() + "]" + x.Values.String() } // PrettyType(s"map[$keys]$values")
func (x *SequenceT) prettyValue() string { return "seq[" + x.T.String() + "]" }                          // PrettyType(s"seq[$t]")
func (x *SetT) prettyValue() string      { return "set[" + x.T.String() + "]" }                          // PrettyType(s"set[$t]")
func (x *MultisetT) prettyValue() string { return "mset[" + x.T.String() + "]" }                         // PrettyType(s"mset[$t]")
func (x *MathMapT) prettyValue() string { // PrettyType(s"dict[$keys]$values")
	return "dict[" + x.Keys.String() + "]" + x.Values.String()
}
func (x *OptionT) prettyValue() string { return "option[" + x.T.String() + "]" } // PrettyType(s"option[$t]")
func (x *DefinedT) prettyValue() string { return x.Name }                        // PrettyType(name)
func (x *PointerT) prettyValue() string { return "*" + x.T.String() }             // PrettyType(s"*$t")
func (x *TupleT) prettyValue() string { // PrettyType(ts.mkString("(", ", ", ")"))
    if x.sourceTypeVector!=nil{
        v,known:=x.ScopedSourceTypeVector();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        return mkString(v.Values(),"(",", ",")",typeString)
    }
	return mkString(x.Ts, "(", ", ", ")", typeString)
}
func (x *PredT) prettyValue() string { // PrettyType(args.mkString("pred(", ", ", ")"))
    if x.sourceTypeVector!=nil{
        v,known:=x.ScopedSourceTypeVector();if !known{panic(sourceDesugarResultVectorUnavailable{})}
        return mkString(v.Values(),"pred(",", ",")",typeString)
    }
	return mkString(x.Args, "pred(", ", ", ")", typeString)
}
// Field inherits the concrete Node.toString, not synthesized case-class
// toString (Scala SyntheticMethods.hasOverridingImplementation).
// Retain the actual Node default formatting path.
func (f *Field) String() string {return formatted(f)}

func (x *StructT) prettyValue() string { // PrettyType(fields.mkString(if (ghost) "ghost " else "" + "struct{", ", ", "}"))
	start := "struct{"
	if x.Ghost {
		// Source if-expression else arm owns the + "struct{" suffix.
		start = "ghost "
	}
	return mkString(x.Fields.Values(), start, ", ", "}", func(f *Field) string { return f.String() })
}
func (x *InterfaceT) prettyValue() string { return "interface{ name is " + x.Name + " }" } // PrettyType(s"interface{ name is $name }")
func (x *DomainT) prettyValue() string    { return "domain{ name is " + x.Name + " }" }    // PrettyType(s"domain{ name is $name }")
func (x *AdtT) prettyValue() string       { return "adt{ name is " + x.Name + " }" }       // PrettyType(s"adt{ name is $name }")
func (x *AdtClauseT) prettyValue() string { // PrettyType(fields.mkString(s"$name{", ", ", "}"))
	return mkString(x.Fields, x.Name+"{", ", ", "}", func(f *Field) string { return f.String() })
}
func (x *ChannelT) prettyValue() string { return "chan " + x.Elem.String() } // PrettyType(s"chan $elem")

// bigIntString is Scala's BigInt.toString (decimal), used by ArrayT.
func bigIntString(b *big.Int) string { return b.String() }
