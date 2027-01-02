// Alternatives of org.eclipse.lsp4j.jsonrpc.messages and their JSON form. The API is documented in API.md.
//
// Source: deps lsp4j (library stand-in, not a Viper source file)

package lsp4j

import (
	"reflect"

	"gobra-direct/viper/rt"
)

// jsonDelegate is implemented by the types whose JSON form is that of another value.
type jsonDelegate interface{ jsonDelegate() any }

// jsonDecoder is implemented by the types that choose their alternative while decoding.
type jsonDecoder interface{ decodeJSON(in *jsonReader) }

// Either holds one of two alternatives. Its JSON form is that of the alternative.
type Either[L, R any] struct {
	left    L
	right   R
	isRight bool
}

func EitherForLeft[L, R any](left L) *Either[L, R]   { return &Either[L, R]{left: left} }
func EitherForRight[L, R any](right R) *Either[L, R] { return &Either[L, R]{right: right, isRight: true} }

// eitherOf converts the alternative that the translated code builds with rt.Left and rt.Right.
func eitherOf[L, R any](e rt.Either[L, R]) *Either[L, R] {
	if e.IsRight() {
		return EitherForRight[L](e.RightGet())
	}
	return EitherForLeft[L, R](e.LeftGet())
}

func (e *Either[L, R]) jsonDelegate() any {
	if e.isRight {
		return e.right
	}
	return e.left
}

// decodeJSON is EitherTypeAdapter.create without checkers: the kind of the next token selects the alternative.
func (e *Either[L, R]) decodeJSON(in *jsonReader) {
	token, left, right := in.peek(), expectedToken(reflect.TypeFor[L]()), expectedToken(reflect.TypeFor[R]())
	switch {
	case token == left && token == right:
		throw(jsonParse, "Ambiguous Either type: token "+string(token)+" matches both alternatives.")
	case token == left:
		decodeValue(in, reflect.ValueOf(&e.left).Elem())
	case token == right:
		e.isRight = true
		decodeValue(in, reflect.ValueOf(&e.right).Elem())
	default:
		throw(jsonParse, "Unexpected token "+string(token)+": expected "+string(left)+" | "+string(right)+" tokens.")
	}
}

// expectedToken is EitherTypeArgument.getExpectedToken.
func expectedToken(t reflect.Type) jsonToken {
	if t == lazyNumberType {
		return tokenNumber
	}
	if t == offsetsType {
		return tokenBeginArray
	}
	switch t.Kind() {
	case reflect.Slice:
		return tokenBeginArray
	case reflect.Bool:
		return tokenBoolean
	case reflect.Int:
		return tokenNumber
	case reflect.String:
		return tokenString
	}
	return tokenBeginObject
}

func (e *Either[L, R]) Equals(other any) bool { return dataEquals(e, other) }
func (e *Either[L, R]) HashCode() int32       { return dataHash(e) }
func (e *Either[L, R]) String() string {
	if e == nil {
		return "null"
	}
	left, right := "null", "null"
	if e.isRight {
		right = plainString(e.right)
	} else {
		left = plainString(e.left)
	}
	return "Either [\n  left = " + left + "\n  right = " + right + "\n]"
}

// Either3 holds one of three alternatives.
type Either3[A, B, C any] struct {
	first  A
	second B
	third  C
	index  int
}

func Either3ForFirst[A, B, C any](first A) *Either3[A, B, C] {
	return &Either3[A, B, C]{first: first, index: 1}
}

func (e *Either3[A, B, C]) jsonDelegate() any {
	switch e.index {
	case 1:
		return e.first
	case 2:
		return e.second
	}
	return e.third
}

func (e *Either3[A, B, C]) Equals(other any) bool { return dataEquals(e, other) }
func (e *Either3[A, B, C]) HashCode() int32       { return dataHash(e) }
func (e *Either3[A, B, C]) String() string {
	if e == nil {
		return "null"
	}
	parts := [3]string{"null", "null", "null"}
	parts[e.index-1] = plainString(e.jsonDelegate())
	return "Either3 [\n  first = " + parts[0] + "\n  second = " + parts[1] + "\n  third = " + parts[2] + "\n]"
}

// RelatedFullDocumentDiagnosticReport is a complete list of diagnostics; its kind is always "full".
type RelatedFullDocumentDiagnosticReport struct {
	kind     string
	resultId *string
	items    []*Diagnostic
}

func NewRelatedFullDocumentDiagnosticReport(items []*Diagnostic) *RelatedFullDocumentDiagnosticReport {
	return &RelatedFullDocumentDiagnosticReport{kind: "full", items: nonNull(items)}
}

func (x *RelatedFullDocumentDiagnosticReport) Equals(other any) bool { return dataEquals(x, other) }
func (x *RelatedFullDocumentDiagnosticReport) HashCode() int32       { return dataHash(x) }
func (x *RelatedFullDocumentDiagnosticReport) String() string        { return dataString(x) }

// DocumentDiagnosticReport is the result of textDocument/diagnostic. LSP4J derives it from an Either of a full and an
// unchanged report; ViperServer only creates full ones.
type DocumentDiagnosticReport struct {
	full *RelatedFullDocumentDiagnosticReport
}

func NewDocumentDiagnosticReport(full *RelatedFullDocumentDiagnosticReport) *DocumentDiagnosticReport {
	return &DocumentDiagnosticReport{full: full}
}

func (x *DocumentDiagnosticReport) jsonDelegate() any     { return x.full }
func (x *DocumentDiagnosticReport) Equals(other any) bool { return dataEquals(x, other) }
func (x *DocumentDiagnosticReport) HashCode() int32       { return dataHash(x) }
func (x *DocumentDiagnosticReport) String() string {
	if x == nil {
		return "null"
	}
	return "DocumentDiagnosticReport [\n  left = " + indented(fieldString(reflect.ValueOf(x.full))) + "\n  right = null\n]"
}
