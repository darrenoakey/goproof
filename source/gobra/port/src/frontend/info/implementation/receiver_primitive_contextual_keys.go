// Source: Gobra baa53cceb32035d0edf36bad9f132a92a16d8d06 Type.scala,
// Ast.scala, TypeInfoImpl.scala and Scala 2.13.18 synthetic products.
// This dormant provider admits primitive, named, recursive container and struct declaration
// products and their actual/ghost receiver pointers. It does not replace any live type relation.
// Java Object.hashCode has no required cross-execution numeric identity;
// the native owner hash is stable per concrete reference within this process.
package implementation

import (
	"hash/maphash"
	"math/big"

	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/util"
)

// The ordinary Scala TypeInfoImpl class has reference equality and default
// object hashing. Use only the native concrete owner, never the package ID,
// structural tree, display value, arbitrary interface, or address arithmetic.
func scalaReceiverOwnerIdentity(ctx st.ContextualTypeContext) (*TypeInfoImpl, bool) {
	owner, ok := ctx.(*TypeInfoImpl)
	return owner, ok && owner != nil
}

func scalaReceiverOwnerIdentityEqual(left, right st.ContextualTypeContext) (equal, known bool) {
	l, lok := scalaReceiverOwnerIdentity(left)
	r, rok := scalaReceiverOwnerIdentity(right)
	return lok && rok && l == r, lok && rok
}

func scalaReceiverOwnerIdentityHash(ctx st.ContextualTypeContext) (uint32, bool) {
	owner, ok := scalaReceiverOwnerIdentity(ctx)
	if !ok {
		return 0, false
	}
	return uint32(maphash.Comparable(util.ScalaSourceObjectIdentitySeed(), owner)), true
}

// The parser actually produces these predeclared syntax classes. Each is a
// zero-arity case class; inherited name, source formatting and node identity
// are not constructor fields. Distinct syntax constructors remain distinct,
// even for semantic aliases such as byte/uint8 and rune/int32.
func scalaReceiverPrimitiveSyntaxTag(typ ast.PType) (string, bool) {
	switch x := typ.(type) {
	case *ast.PBoolType:
		if x != nil { return "PBoolType", true }
	case *ast.PStringType:
		if x != nil { return "PStringType", true }
	case *ast.PPermissionType:
		if x != nil { return "PPermissionType", true }
	case *ast.PIntegerGhostType:
		if x != nil { return "PIntegerGhostType", true }
	case *ast.PIntType:
		if x != nil { return "PIntType", true }
	case *ast.PInt8Type:
		if x != nil { return "PInt8Type", true }
	case *ast.PInt16Type:
		if x != nil { return "PInt16Type", true }
	case *ast.PInt32Type:
		if x != nil { return "PInt32Type", true }
	case *ast.PInt64Type:
		if x != nil { return "PInt64Type", true }
	case *ast.PRune:
		if x != nil { return "PRune", true }
	case *ast.PUIntType:
		if x != nil { return "PUIntType", true }
	case *ast.PUInt8Type:
		if x != nil { return "PUInt8Type", true }
	case *ast.PUInt16Type:
		if x != nil { return "PUInt16Type", true }
	case *ast.PUInt32Type:
		if x != nil { return "PUInt32Type", true }
	case *ast.PUInt64Type:
		if x != nil { return "PUInt64Type", true }
	case *ast.PByte:
		if x != nil { return "PByte", true }
	case *ast.PUIntPtr:
		if x != nil { return "PUIntPtr", true }
	case *ast.PFloat32:
		if x != nil { return "PFloat32", true }
	case *ast.PFloat64:
		if x != nil { return "PFloat64", true }
	}
	return "", false
}

// Parser type names are either one primitive product, PNamedOperand(PIdnUse),
// or a qualified PDot(PNamedOperand(PIdnUse), PIdnUse). No resolution or
// semantic alias normalization belongs in these syntax products.
type scalaReceiverSyntaxName struct {
	tag string
	name string
	qualifier string
}

func scalaReceiverDescribeName(typ ast.PType) (scalaReceiverSyntaxName, bool) {
	if tag, ok := scalaReceiverPrimitiveSyntaxTag(typ); ok {
		return scalaReceiverSyntaxName{tag: tag}, true
	}
	var out scalaReceiverSyntaxName
	switch t := typ.(type) {
	case *ast.PNamedOperand:
		if t == nil || t.Id == nil { return out, false }
		out = scalaReceiverSyntaxName{tag: "PNamedOperand", name: t.Id.Name}
	case *ast.PDot:
		if t == nil || t.Id == nil { return out, false }
		base, ok := t.Base.(*ast.PNamedOperand)
		if !ok || base == nil || base.Id == nil { return out, false }
		out = scalaReceiverSyntaxName{tag: "PDot", name: t.Id.Name, qualifier: base.Id.Name}
	default:
		return out, false
	}
	if _, ok := util.ScalaUTF16StringHash(out.name); !ok { return out, false }
	if _, ok := util.ScalaUTF16StringHash(out.qualifier); !ok { return out, false }
	return out, true
}

func scalaReceiverIdentifierUseHash(name string) (uint32, bool) {
	h, ok := util.ScalaUTF16StringHash(name)
	if !ok { return 0, false }
	return util.ScalaCaseClassValueHash("PIdnUse", h)
}

func scalaReceiverNamedOperandHash(name string) (uint32, bool) {
	h, ok := scalaReceiverIdentifierUseHash(name)
	if !ok { return 0, false }
	return util.ScalaCaseClassValueHash("PNamedOperand", h)
}

func scalaReceiverSyntaxNameHash(n scalaReceiverSyntaxName) (uint32, bool) {
	switch n.tag {
	case "PNamedOperand":
		return scalaReceiverNamedOperandHash(n.name)
	case "PDot":
		base, ok := scalaReceiverNamedOperandHash(n.qualifier)
		if !ok { return 0, false }
		id, ok := scalaReceiverIdentifierUseHash(n.name)
		if !ok { return 0, false }
		return util.ScalaCaseClassValueHash("PDot", base, id)
	default:
		return util.ScalaCaseClassValueHash(n.tag)
	}
}

// NumBase.scala declares four ordinary singleton objects, not case
// objects. Each inherits reference equality/default Object.hashCode, and
// the native finite enum is a one-to-one identity carrier for these four
// objects. As with TypeInfoImpl, numeric identity hashes are not specified
// across executions. Use a stable process hash of the admitted enum,
// rather than a product hash of its name or semantic radix.
func scalaReceiverKnownNumBase(base util.NumBase) bool {
	switch base {
	case util.Binary, util.Octal, util.Hexadecimal, util.Decimal:
		return true
	default:
		return false
	}
}

func scalaReceiverNumBaseIdentityHash(base util.NumBase) (uint32, bool) {
	if !scalaReceiverKnownNumBase(base) { return 0, false }
	return uint32(maphash.Comparable(util.ScalaSourceObjectIdentitySeed(), base)), true
}

// The source literal product contains the numeric BigInt and the original
// radix singleton, even though radix does not alter the literal value.
// Snapshot the BigInt's value; do not retain the mutable native AST field.
type scalaReceiverArrayLiteral struct {
	value *big.Int
	base util.NumBase
}

func scalaReceiverDescribeArrayLiteral(exp ast.PExpression) (*scalaReceiverArrayLiteral, bool) {
	lit, ok := exp.(*ast.PIntLit)
	if !ok || lit == nil || lit.Lit == nil || !scalaReceiverKnownNumBase(lit.Base) { return nil, false }
	return &scalaReceiverArrayLiteral{value: new(big.Int).Set(lit.Lit), base: lit.Base}, true
}

func scalaReceiverArrayLiteralEqual(left, right *scalaReceiverArrayLiteral) bool {
	if left == nil || right == nil { return left == right }
	return left.base == right.base && left.value.Cmp(right.value) == 0
}

func scalaReceiverArrayLiteralHash(lit *scalaReceiverArrayLiteral) (uint32, bool) {
	if lit == nil { return 0, false }
	value, ok := util.ScalaBigIntValueHash(lit.value)
	if !ok { return 0, false }
	base, ok := scalaReceiverNumBaseIdentityHash(lit.base)
	if !ok { return 0, false }
	return util.ScalaCaseClassValueHash("PIntLit", value, base)
}

// The parser builds an array length from expression syntax, not its
// evaluated constant. Signs are already PAdd/PSub(PIntLit(0), operand).
// The supported arithmetic, bitwise, len/cap family retains constructor,
// left/right order, literal radix and signed value, and identifier syntax.
type scalaReceiverArrayExpr struct {
	tag string
	literal *scalaReceiverArrayLiteral
	name scalaReceiverSyntaxName
	children []*scalaReceiverArrayExpr
}

func scalaReceiverDescribeArrayExpr(exp ast.PExpression, active map[ast.PNode]bool) (*scalaReceiverArrayExpr, bool) {
	out := &scalaReceiverArrayExpr{}
	var children []ast.PExpression
	switch e := exp.(type) {
	case *ast.PIntLit:
		literal, ok := scalaReceiverDescribeArrayLiteral(e)
		if !ok { return nil, false }
		out.tag, out.literal = "PIntLit", literal
		return out, true
	case *ast.PNamedOperand:
		name, ok := scalaReceiverDescribeName(e)
		if !ok { return nil, false }
		out.tag, out.name = name.tag, name
		return out, true
	case *ast.PDot:
		name, ok := scalaReceiverDescribeName(e)
		if !ok { return nil, false }
		out.tag, out.name = name.tag, name
		return out, true
	case *ast.PAdd:
		if e == nil { return nil, false }
		out.tag, children = "PAdd", []ast.PExpression{e.Left, e.Right}
	case *ast.PSub:
		if e == nil { return nil, false }
		out.tag, children = "PSub", []ast.PExpression{e.Left, e.Right}
	case *ast.PMul:
		if e == nil { return nil, false }
		out.tag, children = "PMul", []ast.PExpression{e.Left, e.Right}
	case *ast.PDiv:
		if e == nil { return nil, false }
		out.tag, children = "PDiv", []ast.PExpression{e.Left, e.Right}
	case *ast.PMod:
		if e == nil { return nil, false }
		out.tag, children = "PMod", []ast.PExpression{e.Left, e.Right}
	case *ast.PBitAnd:
		if e == nil { return nil, false }
		out.tag, children = "PBitAnd", []ast.PExpression{e.Left, e.Right}
	case *ast.PBitOr:
		if e == nil { return nil, false }
		out.tag, children = "PBitOr", []ast.PExpression{e.Left, e.Right}
	case *ast.PBitXor:
		if e == nil { return nil, false }
		out.tag, children = "PBitXor", []ast.PExpression{e.Left, e.Right}
	case *ast.PBitClear:
		if e == nil { return nil, false }
		out.tag, children = "PBitClear", []ast.PExpression{e.Left, e.Right}
	case *ast.PShiftLeft:
		if e == nil { return nil, false }
		out.tag, children = "PShiftLeft", []ast.PExpression{e.Left, e.Right}
	case *ast.PShiftRight:
		if e == nil { return nil, false }
		out.tag, children = "PShiftRight", []ast.PExpression{e.Left, e.Right}
	case *ast.PBitNegation:
		if e == nil { return nil, false }
		out.tag, children = "PBitNegation", []ast.PExpression{e.Operand}
	case *ast.PLength:
		if e == nil { return nil, false }
		out.tag, children = "PLength", []ast.PExpression{e.Exp}
	case *ast.PCapacity:
		if e == nil { return nil, false }
		out.tag, children = "PCapacity", []ast.PExpression{e.Exp}
	default:
		return nil, false
	}
	// All recursive constructors above are nonnil exact native pointers.
	// Reuse the type product's active identity path; shared DAG nodes are
	// allowed after the current recursive branch returns.
	if active[exp] { return nil, false }
	active[exp] = true
	defer delete(active, exp)
	out.children = make([]*scalaReceiverArrayExpr, 0, len(children))
	for _, child := range children {
		value, ok := scalaReceiverDescribeArrayExpr(child, active)
		if !ok { return nil, false }
		out.children = append(out.children, value)
	}
	return out, true
}

func scalaReceiverArrayExprEqual(left, right *scalaReceiverArrayExpr) bool {
	if left == nil || right == nil { return left == right }
	if left.tag != right.tag || left.name != right.name || len(left.children) != len(right.children) ||
		!scalaReceiverArrayLiteralEqual(left.literal, right.literal) { return false }
	for i, child := range left.children {
		if !scalaReceiverArrayExprEqual(child, right.children[i]) { return false }
	}
	return true
}

func scalaReceiverArrayExprHash(value *scalaReceiverArrayExpr) (uint32, bool) {
	if value == nil { return 0, false }
	switch value.tag {
	case "PIntLit":
		return scalaReceiverArrayLiteralHash(value.literal)
	case "PNamedOperand", "PDot":
		return scalaReceiverSyntaxNameHash(value.name)
	}
	fields := make([]uint32, 0, len(value.children))
	for _, child := range value.children {
		h, ok := scalaReceiverArrayExprHash(child)
		if !ok { return 0, false }
		fields = append(fields, h)
	}
	return util.ScalaCaseClassValueHash(value.tag, fields...)
}

// Source container type syntax is a nested product over its child types,
// not the semantic type obtained by resolution. Only exact concrete native
// pointers below enter the current-path identity map; no arbitrary interface
// value is hashed. A cyclic mutable native AST is not a finite Scala product.
type scalaReceiverSyntaxProduct struct {
	tag string
	leaf scalaReceiverSyntaxName
	children []scalaReceiverSyntaxProduct
	structClauses []scalaReceiverStructClause
	arrayExpr *scalaReceiverArrayExpr
}

func scalaReceiverDescribeProduct(typ ast.PType) (scalaReceiverSyntaxProduct, bool) {
	return scalaReceiverDescribeProductPath(typ, make(map[ast.PNode]bool))
}

func scalaReceiverDescribeProductPath(typ ast.PType, active map[ast.PNode]bool) (scalaReceiverSyntaxProduct, bool) {
	if name, ok := scalaReceiverDescribeName(typ); ok {
		return scalaReceiverSyntaxProduct{tag: name.tag, leaf: name}, true
	}
	var out scalaReceiverSyntaxProduct
	var children []ast.PType
	var structType *ast.PStructType
	var arrayLen ast.PExpression
	switch t := typ.(type) {
	case *ast.PStructType:
		if t == nil { return out, false }
		out.tag, structType = "PStructType", t
	case *ast.PExplicitGhostStructType:
		if t == nil || t.Actual == nil { return out, false }
		out.tag, children = "PExplicitGhostStructType", []ast.PType{t.Actual}
	case *ast.PArrayType:
		if t == nil { return out, false }
		arrayLen = t.Len
		out.tag, children = "PArrayType", []ast.PType{t.Elem}
	case *ast.PSliceType:
		if t == nil { return out, false }
		out.tag, children = "PSliceType", []ast.PType{t.Elem}
	case *ast.PBiChannelType:
		if t == nil { return out, false }
		out.tag, children = "PBiChannelType", []ast.PType{t.Elem}
	case *ast.PSendChannelType:
		if t == nil { return out, false }
		out.tag, children = "PSendChannelType", []ast.PType{t.Elem}
	case *ast.PRecvChannelType:
		if t == nil { return out, false }
		out.tag, children = "PRecvChannelType", []ast.PType{t.Elem}
	case *ast.PSequenceType:
		if t == nil { return out, false }
		out.tag, children = "PSequenceType", []ast.PType{t.Elem}
	case *ast.PSetType:
		if t == nil { return out, false }
		out.tag, children = "PSetType", []ast.PType{t.Elem}
	case *ast.PMultisetType:
		if t == nil { return out, false }
		out.tag, children = "PMultisetType", []ast.PType{t.Elem}
	case *ast.POptionType:
		if t == nil { return out, false }
		out.tag, children = "POptionType", []ast.PType{t.Elem}
	case *ast.PGhostPointerType:
		if t == nil { return out, false }
		out.tag, children = "PGhostPointerType", []ast.PType{t.Elem}
	case *ast.PGhostSliceType:
		if t == nil { return out, false }
		out.tag, children = "PGhostSliceType", []ast.PType{t.Elem}
	case *ast.PMapType:
		if t == nil { return out, false }
		out.tag, children = "PMapType", []ast.PType{t.Key, t.Elem}
	case *ast.PMathematicalMapType:
		if t == nil { return out, false }
		out.tag, children = "PMathematicalMapType", []ast.PType{t.Keys, t.Values}
	case *ast.PDeref:
		if t == nil { return out, false }
		base, ok := t.Base.(ast.PType)
		if !ok { return out, false }
		out.tag, children = "PDeref", []ast.PType{base}
	default:
		return out, false
	}
	if active[typ] { return out, false }
	active[typ] = true
	defer delete(active, typ)
	if out.tag == "PArrayType" {
		var ok bool
		out.arrayExpr, ok = scalaReceiverDescribeArrayExpr(arrayLen, active)
		if !ok { return out, false }
	}
	if structType != nil {
		var ok bool
		out.structClauses, ok = scalaReceiverDescribeStructPath(structType, active)
		return out, ok
	}
	out.children = make([]scalaReceiverSyntaxProduct, 0, len(children))
	for _, child := range children {
		value, ok := scalaReceiverDescribeProductPath(child, active)
		if !ok { return out, false }
		out.children = append(out.children, value)
	}
	return out, true
}

func scalaReceiverSyntaxProductEqual(left, right scalaReceiverSyntaxProduct) bool {
	if left.tag != right.tag || left.leaf != right.leaf || len(left.children) != len(right.children) ||
		!scalaReceiverStructEqual(left.structClauses, right.structClauses) ||
		!scalaReceiverArrayExprEqual(left.arrayExpr, right.arrayExpr) { return false }
	for i, child := range left.children {
		if !scalaReceiverSyntaxProductEqual(child, right.children[i]) { return false }
	}
	return true
}

func scalaReceiverSyntaxProductHash(value scalaReceiverSyntaxProduct) (uint32, bool) {
	if value.tag == "PStructType" { return scalaReceiverStructHash(value.structClauses) }
	if len(value.children) == 0 { return scalaReceiverSyntaxNameHash(value.leaf) }
	fields := make([]uint32, 0, len(value.children)+1)
	if value.tag == "PArrayType" {
		length, ok := scalaReceiverArrayExprHash(value.arrayExpr)
		if !ok { return 0, false }
		fields = append(fields, length)
	}
	for _, child := range value.children {
		h, ok := scalaReceiverSyntaxProductHash(child)
		if !ok { return 0, false }
		fields = append(fields, h)
	}
	return util.ScalaCaseClassValueHash(value.tag, fields...)
}

// PStructType(clauses: Vector[PStructClause]) contains ordered clause
// products, not the flattened fields or semantic StructT map. Admit the
// parser's named fields with admitted recursive syntax and embedded
// unqualified custom names, including explicit ghost wrappers. The shared
// active path includes containing structs and every field's recursive type.
// Other array length expressions and predeclared embedded names remain unknown.
type scalaReceiverStructField struct {
	name string
	typ scalaReceiverSyntaxProduct
}

type scalaReceiverStructClause struct {
	ghost bool
	fields []scalaReceiverStructField
	embeddedTag string
	embeddedName scalaReceiverSyntaxName
	embeddedID string
}

func scalaReceiverDescribeStructPath(typ *ast.PStructType, active map[ast.PNode]bool) ([]scalaReceiverStructClause, bool) {
	if typ == nil { return nil, false }
	clauses := make([]scalaReceiverStructClause, 0, typ.Clauses.Len())
	for _, clause := range typ.Clauses.Values() {
		var out scalaReceiverStructClause
		actual := clause
		if c, ok := clause.(*ast.PExplicitGhostStructClause); ok {
			if c == nil { return nil, false }
			out.ghost = true
			actual = c.Actual
		}
		switch c := actual.(type) {
		case *ast.PFieldDecls:
			if c == nil { return nil, false }
			out.fields = make([]scalaReceiverStructField, 0, c.Fields.Len())
			for _, field := range c.Fields.Values() {
				if field == nil || field.Id == nil { return nil, false }
				typ, ok := scalaReceiverDescribeProductPath(field.Typ, active)
				if !ok { return nil, false }
				if _, ok := util.ScalaUTF16StringHash(field.Id.Name); !ok { return nil, false }
				out.fields = append(out.fields, scalaReceiverStructField{name: field.Id.Name, typ: typ})
			}
		case *ast.PEmbeddedDecl:
			if c == nil || c.Id == nil { return nil, false }
			var typ ast.PUnqualifiedTypeName
			switch e := c.Typ.(type) {
			case *ast.PEmbeddedName:
				if e == nil { return nil, false }
				out.embeddedTag, typ = "PEmbeddedName", e.Typ
			case *ast.PEmbeddedPointer:
				if e == nil { return nil, false }
				out.embeddedTag, typ = "PEmbeddedPointer", e.Typ
			default:
				return nil, false
			}
			// The admitted syntax is a custom PNamedOperand, not a qualified
			// PDot (the parser rejects qualified embeddings). The original
			// PEmbeddedDecl constructor requires id.name == typ.name.
			name, ok := scalaReceiverDescribeName(typ)
			if !ok || name.tag != "PNamedOperand" || c.Id.Name != name.name { return nil, false }
			out.embeddedName, out.embeddedID = name, c.Id.Name
		default:
			return nil, false
		}
		clauses = append(clauses, out)
	}
	return clauses, true
}

func scalaReceiverStructEqual(left, right []scalaReceiverStructClause) bool {
	if len(left) != len(right) { return false }
	for i, l := range left {
		r := right[i]
		if l.ghost != r.ghost || l.embeddedTag != r.embeddedTag ||
			l.embeddedName != r.embeddedName || l.embeddedID != r.embeddedID ||
			len(l.fields) != len(r.fields) { return false }
		for j, field := range l.fields {
			if field.name != r.fields[j].name || !scalaReceiverSyntaxProductEqual(field.typ, r.fields[j].typ) { return false }
		}
	}
	return true
}

func scalaReceiverStructHash(clauses []scalaReceiverStructClause) (uint32, bool) {
	clausesHash := make([]uint32, 0, len(clauses))
	for _, clause := range clauses {
		fieldsHash := make([]uint32, 0, len(clause.fields))
		for _, field := range clause.fields {
			nameHash, ok := util.ScalaUTF16StringHash(field.name)
			if !ok { return 0, false }
			idHash, ok := util.ScalaCaseClassValueHash("PIdnDef", nameHash)
			if !ok { return 0, false }
			typHash, ok := scalaReceiverSyntaxProductHash(field.typ)
			if !ok { return 0, false }
			fieldHash, ok := util.ScalaCaseClassValueHash("PFieldDecl", idHash, typHash)
			if !ok { return 0, false }
			fieldsHash = append(fieldsHash, fieldHash)
		}
		var clauseHash uint32
		var ok bool
		if clause.embeddedTag == "" {
			clauseHash, ok = util.ScalaCaseClassValueHash("PFieldDecls", util.ScalaVectorValueHash(fieldsHash))
		} else {
			nameHash, known := scalaReceiverSyntaxNameHash(clause.embeddedName)
			if !known { return 0, false }
			embeddedHash, known := util.ScalaCaseClassValueHash(clause.embeddedTag, nameHash)
			if !known { return 0, false }
			idNameHash, known := util.ScalaUTF16StringHash(clause.embeddedID)
			if !known { return 0, false }
			idHash, known := util.ScalaCaseClassValueHash("PIdnDef", idNameHash)
			if !known { return 0, false }
			clauseHash, ok = util.ScalaCaseClassValueHash("PEmbeddedDecl", embeddedHash, idHash)
		}
		if !ok { return 0, false }
		if clause.ghost {
			clauseHash, ok = util.ScalaCaseClassValueHash("PExplicitGhostStructClause", clauseHash)
			if !ok { return 0, false }
		}
		clausesHash = append(clausesHash, clauseHash)
	}
	return util.ScalaCaseClassValueHash("PStructType", util.ScalaVectorValueHash(clausesHash))
}

// A descriptor is a transient value of the admitted source product only.
// Source constructor order: wrapper(DeclaredT(PTypeDef/Alias(right, left),
// context)). The left identifier is PIdnDef(name).
type scalaPrimitiveReceiverKey struct {
	wrapper string
	declTag string
	rightTag string
	rightProduct scalaReceiverSyntaxProduct
	leftName string
	owner *TypeInfoImpl
}

func scalaPrimitiveReceiverDescribe(t st.Type) (scalaPrimitiveReceiverKey, bool) {
	var k scalaPrimitiveReceiverKey
	switch p := t.(type) {
	case *st.ActualPointerT:
		if p == nil { return k, false }
		k.wrapper, t = "ActualPointerT", p.Elem()
	case *st.GhostPointerT:
		if p == nil { return k, false }
		k.wrapper, t = "GhostPointerT", p.Elem()
	}
	// At most one pointer wrapper, exactly as the receiver syntax. Unknown
	// composites and cyclic/native malformed pointer products are refused.
	declared, ok := t.(*st.DeclaredT)
	if !ok || declared == nil { return k, false }
	var right ast.PType
	var left *ast.PIdnDef
	switch d := declared.Decl().(type) {
	case *ast.PTypeDef:
		if d == nil { return k, false }
		k.declTag, right, left = "PTypeDef", d.Right, d.Left
	case *ast.PTypeAlias:
		if d == nil { return k, false }
		k.declTag, right, left = "PTypeAlias", d.Right, d.Left
	default:
		return k, false
	}
	k.rightProduct, ok = scalaReceiverDescribeProduct(right)
	k.rightTag = k.rightProduct.tag
	if !ok || left == nil { return k, false }
	k.leftName = left.Name
	if _, ok := util.ScalaUTF16StringHash(k.leftName); !ok { return k, false }
	k.owner, ok = scalaReceiverOwnerIdentity(declared.Context())
	if !ok { return k, false }
	return k, true
}

// Equality is constructor/field equality, with ordinary owner reference
// identity in the final field. Do not compare the hash or invoke hashing.
func scalaPrimitiveReceiverEqual(left, right st.Type) (equal, known bool) {
	l, lok := scalaPrimitiveReceiverDescribe(left)
	r, rok := scalaPrimitiveReceiverDescribe(right)
	if !lok || !rok { return false, false }
	return l.wrapper == r.wrapper && l.declTag == r.declTag &&
		l.rightTag == r.rightTag && scalaReceiverSyntaxProductEqual(l.rightProduct, r.rightProduct) && l.leftName == r.leftName &&
		l.owner == r.owner, true
}

func scalaPrimitiveReceiverHash(t st.Type) (int32, bool) {
	k, ok := scalaPrimitiveReceiverDescribe(t)
	if !ok { return 0, false }
	rightHash, ok := scalaReceiverSyntaxProductHash(k.rightProduct)
	if !ok { return 0, false }
	nameHash, ok := util.ScalaUTF16StringHash(k.leftName)
	if !ok { return 0, false }
	leftHash, ok := util.ScalaCaseClassValueHash("PIdnDef", nameHash)
	if !ok { return 0, false }
	declHash, ok := util.ScalaCaseClassValueHash(k.declTag, rightHash, leftHash)
	if !ok { return 0, false }
	ownerHash, ok := scalaReceiverOwnerIdentityHash(k.owner)
	if !ok { return 0, false }
	declaredHash, ok := util.ScalaCaseClassValueHash("DeclaredT", declHash, ownerHash)
	if !ok { return 0, false }
	if k.wrapper == "" { return int32(declaredHash), true }
	wrappedHash, ok := util.ScalaCaseClassValueHash(k.wrapper, declaredHash)
	return int32(wrappedHash), ok
}

// A dormant insertion-only groupBy wrapper using the independently reviewed
// mutable table. The complete collection is refused if any key is outside
// this family; no partial group can be emitted. As in Scala, admitted source
// products/owner references must not be mutated during the grouping.
// Runtime-dependent owner identity hashes can change bucket order between
// native processes or JVM executions; all exact mutable HashMap operations
// still use the supplied source-law hash, not guessed type strings.
type scalaPrimitiveReceiverGroups[M st.TypeMember] struct {
	groups *receiverMutableGroups[M]
	rejected bool
}

func newScalaPrimitiveReceiverGroups[M st.TypeMember]() *scalaPrimitiveReceiverGroups[M] {
	return &scalaPrimitiveReceiverGroups[M]{groups: newReceiverMutableGroups[M](
		func(t st.Type) int32 {
			h, ok := scalaPrimitiveReceiverHash(t)
			if !ok { panic("admitted contextual receiver key changed during hashing") }
			return h
		},
		func(a, b st.Type) bool {
			equal, ok := scalaPrimitiveReceiverEqual(a, b)
			if !ok { panic("admitted contextual receiver key changed during equality") }
			return equal
		},
	)}
}

func (g *scalaPrimitiveReceiverGroups[M]) Insert(key st.Type, member M) bool {
	if g.rejected { return false }
	if _, ok := scalaPrimitiveReceiverDescribe(key); !ok {
		g.rejected = true
		return false
	}
	g.groups.Insert(key, member)
	return true
}

// Emit is only the mutable groupBy phase, not the subsequent immutable map
// construction or AdvancedMemberSet transform. No current caller is wired.
func (g *scalaPrimitiveReceiverGroups[M]) Emit(put func(st.Type, []M)) bool {
	if g.rejected { return false }
	g.groups.Emit(put)
	return true
}
