package front

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"
)

// Checked raw records are by-value aggregates of checked integer fields.
// One independent binding per field represents every possible value of the
// record, the same way fixed-size array inputs are modeled. Nothing here is
// a heap, a permission or a reference: records are only ever local values
// and value parameters.

const maxRawRecordFields = 8

// rawRecordToken admits, in checked non-heap source, only the tokens a
// top-level record declaration and its uses need. Every other token keeps
// its existing raw verdict.
func rawRecordToken(t rawToken, depth int) bool {
	switch t.tok {
	case token.TYPE, token.STRUCT:
		return depth == 0
	case token.PERIOD, token.COLON:
		return depth > 0
	case token.FOR:
		// A condition-only for statement with no invariant. Its head state
		// is fully arbitrary (every assigned variable is havocked), so body
		// obligations are checked for all possible iterations and nothing
		// about the exit state is ever assumed.
		return depth == 1
	}
	return false
}

// rawRecordDecl accepts exactly one struct type spec with no generics.
func rawRecordDecl(d *ast.GenDecl) bool {
	if d.Tok != token.TYPE || len(d.Specs) != 1 {
		return false
	}
	s, ok := d.Specs[0].(*ast.TypeSpec)
	if !ok || s.TypeParams != nil || !gobraIdentifier(s.Name.Name) || gobraScalarType(s.Name.Name, true) {
		return false
	}
	st, ok := s.Type.(*ast.StructType)
	return ok && func() bool { _, _, ok := rawRecordSyntax(st); return ok }()
}

// rawRecordField accepts a parameter, result or receiver of a declared
// record type. Resolution to a real record happens in the type-checked pass.
func rawRecordField(f *ast.Field) bool {
	id, ok := f.Type.(*ast.Ident)
	if !ok || !gobraIdentifier(id.Name) || gobraScalarType(id.Name, true) || id.Name == "true" || id.Name == "false" {
		return false
	}
	for _, n := range f.Names {
		if n.Name == "_" || gobraScalarType(n.Name, true) || n.Name == "true" || n.Name == "false" {
			return false
		}
	}
	return true
}

func rawReceiver(r *ast.FieldList) bool {
	return r != nil && r.NumFields() == 1 && r.List[0].Type != nil && rawRecordField(r.List[0])
}

// rawRecordSyntax admits a top-level struct of named, non-Boolean scalar
// integer fields. No tags, embedded fields, nesting or pointers.
func rawRecordSyntax(s *ast.StructType) (*ast.Ident, []*ast.Ident, bool) {
	if s.Fields == nil || len(s.Fields.List) == 0 || len(s.Fields.List) > maxRawRecordFields {
		return nil, nil, false
	}
	var names []*ast.Ident
	for _, f := range s.Fields.List {
		id, ok := f.Type.(*ast.Ident)
		if !ok || id.Name == "bool" || !gobraScalarType(id.Name, true) || f.Tag != nil || len(f.Names) == 0 {
			return nil, nil, false
		}
		for _, n := range f.Names {
			if gobraScalarType(n.Name, true) || n.Name == "true" || n.Name == "false" || !gobraIdentifier(n.Name) {
				return nil, nil, false
			}
			names = append(names, n)
		}
		if len(names) > maxRawRecordFields {
			return nil, nil, false
		}
	}
	return nil, names, true
}

// rawRecord returns the record type for a named type declared in the
// snapshot itself, never a scalar or an external type.
func rawRecord(t types.Type) (*types.Struct, bool) {
	named, ok := t.(*types.Named)
	if !ok {
		return nil, false
	}
	s, ok := named.Underlying().(*types.Struct)
	if !ok || s.NumFields() == 0 || s.NumFields() > maxRawRecordFields {
		return nil, false
	}
	for i := 0; i < s.NumFields(); i++ {
		if _, ok := scalarWidth(s.Field(i).Type(), 64); !ok || s.Field(i).Embedded() {
			return nil, false
		}
	}
	return s, true
}

// rawRecordFields lists the record's scalar fields in declaration order and
// reports whether every one is an integer accepted at this int width.
func rawRecordFields(s *types.Struct, intWidth int) ([]*types.Var, bool) {
	fields := make([]*types.Var, s.NumFields())
	for i := range fields {
		f := s.Field(i)
		w, ok := scalarWidth(f.Type(), intWidth)
		if !ok || w.width == 0 {
			return nil, false
		}
		fields[i] = f
	}
	return fields, true
}

// recordInput creates one fresh input binding for each field of a record
// parameter or receiver and indexes them by the record variable.
func (l *lowerer) recordInput(v *types.Var) ([]*Expr, bool) {
	s, ok := rawRecord(v.Type())
	if !ok {
		return nil, false
	}
	fields, ok := rawRecordFields(s, l.intWidth)
	if !ok {
		return nil, false
	}
	if l.records == nil {
		l.records = make(map[types.Object]map[types.Object]*Expr)
	}
	shapeOf := make(map[types.Object]*Expr, len(fields))
	values := make([]*Expr, len(fields))
	for i, f := range fields {
		w, _ := scalarWidth(f.Type(), l.intWidth)
		e := term("var", w)
		e.Name = fmt.Sprintf("%s.%s", v.Name(), f.Name())
		l.entry[f] = e
		shapeOf[f] = e
		values[i] = e
	}
	l.records[v] = shapeOf
	return values, true
}

// recordLiteral lowers a positional or keyed composite literal by binding
// each field to its checked, evaluated element expression.
func (ev evaluation) recordLiteral(x *ast.CompositeLit, s *types.Struct) ([]*types.Var, []*Expr, error) {
	fields, ok := rawRecordFields(s, ev.intWidth)
	if !ok {
		return nil, nil, unsupported(ev.position(x.Pos()), "record literal requires bounded integer fields")
	}
	byName := make(map[string]*types.Var, len(fields))
	for _, f := range fields {
		byName[f.Name()] = f
	}
	var order []*types.Var
	values := make([]*Expr, len(fields))
	seen := make(map[*types.Var]bool, len(fields))
	keyed := len(x.Elts) > 0
	for i, elt := range x.Elts {
		var f *types.Var
		var value ast.Expr
		if kv, ok := elt.(*ast.KeyValueExpr); ok {
			id, ok := kv.Key.(*ast.Ident)
			if !ok {
				return nil, nil, unsupported(ev.position(kv.Key.Pos()), "record literal key must be a field name")
			}
			f, ok = byName[id.Name]
			if !ok {
				return nil, nil, unsupported(ev.position(id.Pos()), "unknown record field %q", id.Name)
			}
			value = kv.Value
		} else {
			if keyed {
				return nil, nil, unsupported(ev.position(elt.Pos()), "record literal mixes keyed and positional elements")
			}
			if i >= len(fields) {
				return nil, nil, unsupported(ev.position(elt.Pos()), "too many record literal elements")
			}
			f = fields[i]
			value = elt
		}
		if seen[f] {
			return nil, nil, unsupported(ev.position(elt.Pos()), "duplicate record field %q", f.Name())
		}
		seen[f] = true
		out, err := ev.expr(value, ev.path)
		if err != nil {
			return nil, nil, err
		}
		w, _ := scalarWidth(f.Type(), ev.intWidth)
		if out.shape() != w {
			return nil, nil, unsupported(ev.position(elt.Pos()), "record field %q shape mismatch", f.Name())
		}
		order = append(order, f)
		values[slices.Index(fields, f)] = out
	}
	if len(order) != len(fields) {
		return nil, nil, unsupported(ev.position(x.Pos()), "record literal must initialize every field")
	}
	return fields, values, nil
}

// recordCallArgument implements the source-site rule for MethodCall's
// aggregate arguments in Gobra v26.09 OverflowChecksTransform:
// genOverflowChecksExprs anchors the emitted assertion at expr.info, even
// when a checked subexpression supplies the witness. StructLit receives
// the literal-value position (the opening brace), not its type name. Do not relocate nil,
// divide-by-zero or other checks, or change direct local literal sites.
func (ev evaluation) recordCallArgument(x *ast.CompositeLit, s *types.Struct) ([]*types.Var, []*Expr, error) {
	record := ev.record
	if record == nil {
		return nil, nil, unsupported(ev.position(x.Pos()), "record call argument requires a checked call site")
	}
	ev.record = func(path *Expr, g Goal) error {
		if strings.HasPrefix(g.Reason, "integer overflow:") && !g.ModelBoundary {
			g.Position = ev.position(x.Lbrace)
		}
		return record(path, g)
	}
	return ev.recordLiteral(x, s)
}

// selectField reads one record field as an ordinary checked term.
func (ev evaluation) selectField(x *ast.SelectorExpr) (*Expr, error) {
	fail := func(format string, args ...any) (*Expr, error) {
		return nil, unsupported(ev.position(x.Pos()), format, args...)
	}
	if !ev.rawChecked || ev.records == nil {
		return fail("field selection requires a checked record value")
	}
	id, ok := ast.Unparen(x.X).(*ast.Ident)
	if !ok {
		return fail("field selection requires a named record value")
	}
	obj := ev.info.Uses[id]
	shapeOf, ok := ev.records[obj]
	if !ok {
		return fail("field selection requires a bound record value")
	}
	// Resolve the field by identity inside the receiver's declared record,
	// so a same-named field of another record can never alias it.
	var f *types.Var
	if st := structOf(ev.info.TypeOf(id)); st != nil {
		for i := 0; i < st.NumFields(); i++ {
			if st.Field(i).Name() == x.Sel.Name {
				f = st.Field(i)
				break
			}
		}
	}
	if f == nil {
		return fail("unknown record field %q", x.Sel.Name)
	}
	value, ok := shapeOf[f]
	if !ok {
		return fail("record field %q is not a bound integer field", f.Name())
	}
	return value, nil
}

// bindRecord declares a local record variable from a composite literal or a
// copy of another record value. Every field gets the source term of its
// element; nothing about the record is assumed beyond its fields.
func (l *lowerer) bindRecord(id *ast.Ident, v types.Object, init ast.Expr, ev evaluation, s state) (bool, error) {
	st, ok := rawRecord(v.Type())
	if !ok {
		return false, nil
	}
	if lit, ok := ast.Unparen(init).(*ast.CompositeLit); ok {
		if _, isNamed := ev.info.TypeOf(lit).(*types.Named); !isNamed || ev.info.TypeOf(lit) == nil || ev.info.TypeOf(lit) != v.Type() {
			return true, unsupported(l.position(lit.Pos()), "record literal type must be the declared local record")
		}
		declared, values, err := ev.recordLiteral(lit, st)
		if err != nil {
			return true, err
		}
		if l.records == nil {
			l.records = make(map[types.Object]map[types.Object]*Expr)
		}
		bound := make(map[types.Object]*Expr, len(declared))
		for i, f := range declared {
			bound[f] = values[i]
		}
		l.records[v] = bound
		return true, nil
	}
	if src, ok := ast.Unparen(init).(*ast.Ident); ok {
		from := ev.info.Uses[src]
		if from != nil && from.Type() != nil && from.Type() != v.Type() {
			return true, unsupported(l.position(src.Pos()), "record copy requires a value of the same declared record type")
		}
		bound := l.records[from]
		if bound == nil {
			return true, unsupported(l.position(src.Pos()), "record copy source is not a bound record value")
		}
		if l.records == nil {
			l.records = make(map[types.Object]map[types.Object]*Expr)
		}
		l.records[v] = maps.Clone(bound)
		return true, nil
	}
	return true, unsupported(l.position(init.Pos()), "only a record literal or a record copy initializes a record local")
}

// structOf returns the declared struct of a record type.
func structOf(t types.Type) *types.Struct {
	s, ok := rawRecord(t)
	if !ok {
		return nil
	}
	return s
}
