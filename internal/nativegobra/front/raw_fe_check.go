package front

import (
	"cmp"
	"go/ast"
	"go/token"
	"math/big"
	"slices"
)

// The checker follows info/implementation of Gobra v26.09, configured as its
// regression tests are: a pure function needs no measure. As there, the rule of
// a node applies only if all its children are well-defined, so one mistake gives
// one error. feInvalid stands for "not well-defined".

// feEntity is what a name means.
type feEntity struct {
	kind   string // var, param, result, bound, const, type, func, method, field, multiple
	late   bool   // looked up after all others, see collectLate
	id     *ast.Ident
	typ    *feType
	ghost  bool // declared ghost, or in ghost code
	shared bool
	// from and index: the value a local variable starts with, for its ghostness.
	from   ast.Expr
	index  int
	fn     *ast.FuncDecl
	spec   *feSpec
	con    *ast.ValueSpec
	iota   int
	broken bool // a constant whose value has an error; with a type it can still be used
	state  int  // of a constant or an alias: 0 new, 1 in work, 2 done
	alias  *ast.TypeSpec
	decl   *ast.TypeSpec // of a type, also of an alias
	data   any           // of the lane that made the entity
}

func (n *feEntity) variable() bool {
	return n.kind == "var" || n.kind == "param" || n.kind == "result" || n.kind == "bound"
}

type feEnv struct {
	up    *feEnv
	names map[string]*feEntity
}

type feCheck struct {
	f        *feFile
	pkg      map[string]*feEntity
	env      *feEnv
	types    map[ast.Expr]*feType
	within   map[ast.Node]bool // expressions, types and statements in ghost code
	inside   map[*ast.ReturnStmt]*ast.FuncDecl
	asType   map[ast.Expr]bool       // expressions that were read as types
	endless  map[*feDecl]bool        // types that contain themselves, see closes
	hidden   map[string]bool         // names of constructors that mean another member, see collectLate
	promoted map[*ast.Ident][]string // the embedded fields that lead to a selected method
	covered  map[ast.Node][]string   // see covers
	data     map[string]any          // of each lane
	meaning  map[ast.Node]any        // see record
	nils     map[*ast.Ident]*feType  // what each nil is the nil of, see nilTypes
	values   map[*feEntity]*big.Int
	want     map[ast.Expr]*feType // see context
	pending  string               // the label of the statement that comes next
	uses     map[*ast.Ident]*feEntity
	valid    map[ast.Node]bool // of every node that is not an expression
	methods  map[*feDecl]map[string]*feEntity
	labels   map[string]int
	loops    []string // labels of the enclosing loops, innermost last
	issues   []RawTypeDiagnostic
	refused  error
	ghost    bool // inside ghost code
	pre      bool // inside a precondition
	inConst  bool
	iota     int
	locals   map[*ast.FuncDecl][]*feEntity
	links    *flowLinks // to other packages, or nil
}

// report records a type error of Gobra's at its site.
func (c *feCheck) report(p token.Pos, format string, a ...any) {
	err := unsupported(c.f.at(p), format, a...)
	c.issues = append(c.issues, RawTypeDiagnostic{c.f.at(p), err.Error()})
}

// refuse records that the file is outside what is modelled.
func (c *feCheck) refuse(p token.Pos, format string, a ...any) {
	if c.refused == nil {
		c.refused = unsupported(c.f.at(p), format, a...)
	}
}

// typeOf is the type that the checker gave to an expression or a type
// expression. feUnknown means that it has not seen it.
func (c *feCheck) typeOf(e ast.Expr) *feType {
	if t, ok := c.types[feUnparen(e)]; ok {
		return t
	}
	return feUnknown
}

func feBad(t *feType) bool { return t == nil || t == feInvalid || t == feUnknown }

// ---- names

func (c *feCheck) open()  { c.env = &feEnv{up: c.env, names: map[string]*feEntity{}} }
func (c *feCheck) close() { c.env = c.env.up }

// define adds a local name. A second one in the same scope is an error at the
// second, and every use after it has no meaning.
func (c *feCheck) define(sc *feScope, id *ast.Ident, n *feEntity) {
	n.id = id
	c.uses[id] = n
	if id.Name == "_" {
		return
	}
	if c.env.names[id.Name] != nil {
		c.report(id.Pos(), "got duplicate identifier %s", id.Name)
		c.env.names[id.Name] = &feEntity{kind: "multiple", id: id, typ: feInvalid}
		return
	}
	c.env.names[id.Name] = n
	c.locals[sc.fn] = append(c.locals[sc.fn], n)
}

// lookup is what a name means where the check is.
func (c *feCheck) lookup(name string) *feEntity {
	if n := c.declared(name); n != nil {
		return n
	}
	if n := c.unqualified(name); n != nil {
		return n
	}
	n := c.pkg[name]
	if n != nil && n.kind == "ambiguous" {
		c.refuse(n.id.Pos(), "a use of %s, which two types declare", name)
	}
	return n
}

// declared is lookup without members of an import with a dot and names looked up last.
func (c *feCheck) declared(name string) *feEntity {
	c.unsealed(name)
	for e := c.env; e != nil; e = e.up {
		if n := e.names[name]; n != nil {
			return n
		}
	}
	if n := c.pkg[name]; n != nil && !n.late {
		return n
	}
	return nil
}

// feForeign are the predeclared names whose meaning is not modelled.
var feForeign = map[string]bool{
	"append": true, "copy": true, "close": true, "Invariant": true, "PredTrue": true, "any": true, "error": true, "panic": true,
	"EstablishInvariant": true, "comparable": true, "complex64": true, "complex128": true, "print": true, "println": true,
	"IsChannel": true, "SendChannel": true, "RecvChannel": true, "Closed": true, "ClosureDebt": true, "Token": true,
	"min": true, "max": true, "clear": true, "delete": true, "recover": true, "real": true, "imag": true, "complex": true,
}

// ---- files

// feCheckFile checks one file that is a package of its own.
func feCheckFile(f *feFile) (c *feCheck, err error) { return feCheckIn(f, nil) }

// feCheckIn checks one package, whose files are joined in f. The packages that links
// names were checked before.
func feCheckIn(f *feFile, links *flowLinks) (c *feCheck, err error) {
	c = &feCheck{
		f: f, pkg: map[string]*feEntity{}, types: map[ast.Expr]*feType{}, want: map[ast.Expr]*feType{}, asType: map[ast.Expr]bool{}, within: map[ast.Node]bool{}, inside: map[*ast.ReturnStmt]*ast.FuncDecl{}, endless: map[*feDecl]bool{}, hidden: map[string]bool{}, promoted: map[*ast.Ident][]string{}, covered: map[ast.Node][]string{}, data: map[string]any{}, meaning: map[ast.Node]any{}, nils: map[*ast.Ident]*feType{}, values: map[*feEntity]*big.Int{}, uses: map[*ast.Ident]*feEntity{}, valid: map[ast.Node]bool{},
		methods: map[*feDecl]map[string]*feEntity{}, locals: map[*ast.FuncDecl][]*feEntity{}, iota: -1,
	}
	c.linked(links)
	if err := feAdmit(f); err != nil {
		return nil, err
	}
	defer func() {
		if r := recover(); r != nil {
			stop, ok := r.(feStop)
			if !ok {
				panic(r)
			}
			c, err = nil, stop.err
		}
	}()
	c.collect()
	for _, d := range f.file.Decls {
		if g, ok := d.(*ast.GenDecl); ok {
			c.general(g)
		}
	}
	for _, d := range f.file.Decls {
		if fn, ok := d.(*ast.FuncDecl); ok {
			c.function(fn)
		}
	}
	feEach(func(t *feTyping) {
		if t.Bodies != nil {
			t.Bodies(c)
		}
	})
	if c.refused != nil {
		return nil, c.refused
	}
	c.separate()
	feEach(func(t *feTyping) {
		if t.Last != nil {
			t.Last(c)
		}
	})
	if c.refused != nil {
		return nil, c.refused
	}
	if len(c.issues) == 0 {
		if err := c.unexplained(); err != nil {
			return nil, err
		}
	}
	slices.SortStableFunc(c.issues, func(a, b RawTypeDiagnostic) int {
		return cmp.Or(cmp.Compare(a.Position.Filename, b.Position.Filename), cmp.Compare(a.Position.Offset, b.Position.Offset))
	})
	// One annotation upstream stands for every error of its line.
	c.issues = slices.CompactFunc(c.issues, feSameLine)
	return c, nil
}

// unexplained refuses a file in which a node is not well-defined although no error
// was reported and nothing was refused: some rule kept its reason to itself.
func (c *feCheck) unexplained() error { // the maps may have nodes of other packages
	var at token.Pos
	note := func(p token.Pos) {
		if !at.IsValid() || p < at {
			at = p
		}
	}
	for e, t := range c.types {
		if feBad(t) && c.mine(e.Pos()) {
			note(e.Pos())
		}
	}
	for n, ok := range c.valid {
		if !ok && c.mine(n.Pos()) {
			note(n.Pos())
		}
	}
	if !at.IsValid() {
		return nil
	}
	return unsupported(c.f.at(at), "this was found invalid without a reason")
}

// feCore are the constructs that this file and its neighbours type. Any other
// needs a registered key.
var feCore = func() map[string]bool {
	m := map[string]bool{}
	for _, k := range []string{
		"name", "sel", "call", "bin:==>", "bin:===", "bin:!==", "form:?:", "form:old", "form:old[]", "form:forall", "form:exists", "form:let",
		"form:reveal", "form:writePerm", "form:noPerm", "type:name", "type:struct", "type:ghost struct",
		"stmt:++", "stmt:--", "stmt:block", "stmt:empty", "stmt:declaration", "stmt:expression", "stmt::=", "stmt:if", "stmt:for", "stmt:return",
		"stmt:break", "stmt:continue", "stmt:label", "stmt:ghost", "stmt:assert", "stmt:refute", "stmt:assume", "stmt:inhale",
		"stmt:exhale", "stmt::|", "stmt:assert by", "stmt:assert by contra",
	} {
		m[k] = true
	}
	for op := range feAssigns {
		m["stmt:"+op] = true
	}
	return m
}()

// feAdmit refuses a file with a construct that nobody types, wherever it is.
func feAdmit(f *feFile) error {
	var err error
	bad := func(n ast.Node, what string) {
		if err == nil {
			err = unsupported(f.at(n.Pos()), "%s is outside the shared checker", what)
		}
	}
	has := func(key string) bool { return key != "" && (feCore[key] || feStems[key]) }
	if f.options {
		bad(f.file, "an option comment")
	}
	unknown := f.feWalk(f.file, func(n ast.Node) bool {
		if s := f.specs[n]; s != nil && (s.mayInit || s.opensInv || s.atomic || s.backend) {
			bad(n, "a mayInit, opensInvariants, atomic or backend specification")
		}
		switch x := n.(type) {
		case *ast.File, *ast.CaseClause, *ast.ValueSpec, *ast.TypeSpec, *ast.Field, *ast.FuncDecl, *ast.KeyValueExpr, *ast.ParenExpr:
		case *ast.GenDecl:
			if x.Tok == token.IMPORT {
				bad(n, "an import")
			}
		case *feMember:
			typed := false
			feEach(func(t *feTyping) { typed = typed || t.Members[x.Op] })
			if !typed {
				bad(n, x.Op)
			}
		case *ast.FuncType: // of a declaration; feTypeKey decides about the others
		case ast.Stmt:
			if k := feStmtKey(x); !has(k) {
				bad(n, k)
			}
		case ast.Expr:
			if e, t := feExprStem(x), feTypeKey(x); !has(e) && !has(t) {
				bad(n, e+t)
			}
		default:
			bad(n, "this construct")
		}
		return err == nil
	})
	if err == nil && unknown != nil {
		bad(unknown, "this construct")
	}
	return err
}

// ---- package members

// collectLate adds a constructor of an ADT or a function of a domain. Upstream has a table
// for them that is looked up last, after the package and the imports with a dot
// (NameResolution.scala:295-318, 441-448), and reports no duplicate in it or with it: the
// other member has the name. c.pkg has both tables, as topLevelEnvironment (:343-348), which
// is what an import sees. An entity in it that is late has no other member before it.
//
// Upstream makes that table of a sequence, and I did not read which of two entries of one
// name it keeps, so lookup refuses the name then. Refused here is what would give two
// functions of the Viper program one name (Desugar.scala:4070-4078).
func (c *feCheck) collectLate(id *ast.Ident, n *feEntity) {
	n.id, n.late = id, true
	c.uses[id] = n
	if id.Name == "_" {
		return
	}
	had := c.pkg[id.Name]
	named := func(n *feEntity) bool { return n.kind == "func" || n.kind == "pred" }
	switch {
	case feForeign[id.Name] || feBasic(id.Name) != nil:
		c.refuse(id.Pos(), "redeclaration of %s", id.Name)
	case had == nil:
		c.pkg[id.Name] = n
	case had.kind == "multiple" || n.kind == "func" && (named(had) || had.kind == "ambiguous"):
		c.refuse(id.Pos(), "a second declaration of %s", id.Name)
	case had.late:
		c.pkg[id.Name] = &feEntity{kind: "ambiguous", late: true, id: id, typ: feUnknown}
	default:
		c.hidden[id.Name] = true
	}
}

func (c *feCheck) collect() {
	add := func(id *ast.Ident, n *feEntity) {
		n.id = id
		c.uses[id] = n
		if id.Name == "_" {
			return
		}
		had := c.pkg[id.Name]
		if had == nil && feForeign[id.Name] {
			c.refuse(id.Pos(), "redeclaration of %s", id.Name)
		}
		if had == nil && feBasic(id.Name) == nil {
			c.pkg[id.Name] = n
			return
		}
		// All declarations of the name are errors, not only the later ones.
		c.report(id.Pos(), "got duplicate identifier %s", id.Name)
		if had != nil && had.kind != "multiple" {
			c.report(had.id.Pos(), "got duplicate identifier %s", id.Name)
		}
		c.pkg[id.Name] = &feEntity{kind: "multiple", id: id, typ: feInvalid}
	}
	for _, d := range c.f.file.Decls {
		switch x := d.(type) {
		case *ast.GenDecl:
			for i, s := range x.Specs {
				switch s := s.(type) {
				case *ast.TypeSpec:
					if s.Assign.IsValid() {
						add(s.Name, &feEntity{kind: "type", alias: s, decl: s, ghost: c.f.ghost[s]})
						continue
					}
					decl := &feDecl{Name: s.Name, Ghost: c.f.ghost[s]}
					add(s.Name, &feEntity{kind: "type", decl: s, ghost: decl.Ghost, typ: &feType{Kind: "named", Decl: decl}, state: 2})
				case *ast.ValueSpec:
					if x.Tok != token.CONST {
						c.refuse(s.Pos(), "global variables are outside the shared checker")
						continue
					}
					if c.f.ghost[s] {
						c.refuse(s.Pos(), "ghost constants are outside the shared checker")
					}
					if len(s.Names) > 1 && len(s.Values) != 0 {
						c.refuse(s.Pos(), "several constants on one line")
					}
					for _, id := range s.Names {
						add(id, &feEntity{kind: "const", con: s, iota: i})
					}
				}
			}
		case *ast.FuncDecl:
			spec := c.f.specs[x]
			if spec.trusted {
				x.Body = nil // as Gobra's parser does
			}
			if x.Name.Name == "_" || x.Name.Name == "init" {
				c.refuse(x.Pos(), "function %s", x.Name.Name)
			}
			if x.Recv == nil {
				add(x.Name, &feEntity{kind: "func", fn: x, spec: spec, ghost: c.f.ghost[x]})
			}
		}
	}
	feEach(func(t *feTyping) {
		if t.Names != nil {
			t.Names(c, add)
		}
	})
	feEach(func(t *feTyping) {
		if t.Late != nil {
			t.Late(c, c.collectLate)
		}
	})
	// Types first, since everything else refers to them.
	for _, d := range c.f.file.Decls {
		if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.TYPE {
			for _, s := range g.Specs {
				s := s.(*ast.TypeSpec)
				old := c.ghost
				c.ghost = c.f.ghost[s]
				if n := c.uses[s.Name]; s.Assign.IsValid() {
					c.aliased(n)
				} else {
					n.typ.Decl.Under = c.typ(&feScope{}, s.Type)
					c.closes(n.typ.Decl)
				}
				c.ghost = old
			}
		}
	}
	for _, d := range c.f.file.Decls {
		x, ok := d.(*ast.FuncDecl)
		if !ok || x.Recv == nil {
			continue
		}
		n := &feEntity{kind: "method", id: x.Name, fn: x, spec: c.f.specs[x], ghost: c.f.ghost[x]}
		c.uses[x.Name] = n
		old := c.ghost
		c.ghost = n.ghost
		t := c.typ(&feScope{}, x.Recv.List[0].Type)
		c.ghost = old
		if feIsPointer(t) {
			t = t.Elem
		}
		if t.Kind != "named" {
			c.refuse(x.Pos(), "a receiver that is not a type of this file")
			continue
		}
		if c.methods[t.Decl] == nil {
			c.methods[t.Decl] = map[string]*feEntity{}
		}
		if _, field := c.fieldOf(t, x.Name.Name); c.methods[t.Decl][x.Name.Name] != nil || field {
			c.refuse(x.Pos(), "two members with one name")
		}
		c.methods[t.Decl][x.Name.Name] = n
	}
	feEach(func(t *feTyping) {
		if t.Resolve != nil {
			t.Resolve(c)
		}
	})
}

// aliased is the type that an alias stands for.
func (c *feCheck) aliased(n *feEntity) *feType {
	if n.alias != nil && n.state == 0 {
		old := c.ghost
		c.ghost = n.ghost
		defer func() { c.ghost = old }()
		n.state = 1
		n.typ = c.typ(&feScope{}, n.alias.Type)
		n.state = 2
	}
	if n.state == 1 {
		c.refuse(n.id.Pos(), "a type alias that refers to itself")
		return feInvalid
	}
	return n.typ
}

// general checks what needs all types to be known.
func (c *feCheck) general(g *ast.GenDecl) {
	switch g.Tok {
	case token.TYPE:
		for _, s := range g.Specs {
			s := s.(*ast.TypeSpec)
			c.valid[s] = c.structs(s.Type)
		}
	case token.CONST:
		// A line is checked only if every expression of the block is fine.
		ok := true
		for _, s := range g.Specs {
			for _, id := range s.(*ast.ValueSpec).Names {
				ok = c.constant(c.uses[id]) && !c.uses[id].broken && ok
			}
		}
		for i, s := range g.Specs {
			s := s.(*ast.ValueSpec)
			values, of := s.Values, c.f.implicit[s]
			if of != nil {
				values = of.Values
			}
			switch {
			case len(values) == 0:
				// Reported at each name by constant.
			case ok:
				c.constantLine(s, values[0], c.uses[s.Names[0]], i)
			}
			c.valid[s] = ok
		}
	}
}

// structs checks the struct types in a type: recursion and pointer fields.
func (c *feCheck) structs(e ast.Expr) bool {
	ok := true
	c.f.feWalk(e, func(n ast.Node) bool {
		if m, is := n.(*ast.MapType); is && c.isEndless(c.typeOf(m.Key), map[*feDecl]bool{}) {
			// Upstream asks whether the key is comparable, and that does not end.
			c.refuse(m.Pos(), "a map with a recursive key")
			ok = false
		}
		x, is := n.(*ast.StructType)
		if !is {
			return true
		}
		for _, f := range x.Fields.List { // inner structs first: an error there hides this one
			if !c.structs(f.Type) {
				ok = false
			}
			if t := c.typeOf(f.Type); feIsPointer(t) && feIsPointer(feUnder(t.Elem)) {
				c.refuse(f.Pos(), "a field with a pointer to a pointer")
			}
			if feBad(c.typeOf(f.Type)) {
				ok = false
			}
		}
		ok = ok && c.finite(x)
		return false
	})
	return ok
}

// signature is the type of a function or method, or feInvalid.
func (c *feCheck) signature(n *feEntity) *feType {
	if n.typ != nil {
		return n.typ
	}
	old := c.ghost
	c.ghost = n.ghost
	defer func() { c.ghost = old }()
	t := &feType{Kind: "func"}
	ok := true
	read := func(l *ast.FieldList) (out []*feType) {
		if l == nil {
			return nil
		}
		for _, f := range l.List {
			ft := c.fieldType(&feScope{fn: n.fn}, f)
			ok = ok && !feBad(ft)
			for range max(1, len(f.Names)) {
				out = append(out, ft)
			}
		}
		return out
	}
	t.Args = read(n.fn.Type.Params)
	if rs := read(n.fn.Type.Results); len(rs) == 1 {
		t.Elem = rs[0]
	} else {
		t.Elem = &feType{Kind: "tuple", Args: rs}
	}
	if n.typ = t; !ok {
		n.typ = feInvalid
	}
	return n.typ
}

// fieldType is the type of a parameter or field, which is ghost code if it is
// declared ghost.
func (c *feCheck) fieldType(sc *feScope, f *ast.Field) *feType {
	old := c.ghost
	c.ghost = old || c.f.ghost[f]
	defer func() { c.ghost = old }()
	return c.typ(sc, f.Type)
}

// feParams calls visit for every parameter of a list, named or not.
func feParams(l *ast.FieldList, visit func(f *ast.Field, id *ast.Ident)) {
	if l == nil {
		return
	}
	for _, f := range l.List {
		if len(f.Names) == 0 {
			visit(f, nil)
		}
		for _, id := range f.Names {
			visit(f, id)
		}
	}
}

func (c *feCheck) function(fn *ast.FuncDecl) {
	n, spec := c.uses[fn.Name], c.f.specs[fn]
	sc := &feScope{fn: fn}
	c.ghost = n.ghost
	defer func() { c.ghost, c.env = false, nil }()
	c.open()
	c.labels, c.loops = map[string]int{}, nil
	ok := true
	declare := func(l *ast.FieldList, kind string) (count int) {
		feParams(l, func(f *ast.Field, id *ast.Ident) {
			count++
			t := c.fieldType(sc, f)
			ok = ok && !feBad(t)
			if id != nil {
				had := len(c.issues)
				c.define(sc, id, &feEntity{kind: kind, typ: t, ghost: c.ghost || c.f.ghost[f], shared: c.f.shared[id]})
				ok = ok && had == len(c.issues)
			}
		})
		return count
	}
	declare(fn.Recv, "param")
	params := declare(fn.Type.Params, "param")
	results := declare(fn.Type.Results, "result")
	ok = c.specification(sc, spec) && ok
	if fn.Body != nil {
		c.collectLabels(fn.Body)
		// The body shares the scope of the parameters.
		ok = c.block(sc, fn.Body, false) && ok
	}
	if c.valid[fn] = ok; !ok {
		return
	}
	at := spec.pos
	bad := func(p token.Pos, format string, a ...any) {
		c.report(p, format, a...)
		c.valid[fn] = false
	}
	last := 0
	feParams(fn.Type.Params, func(f *ast.Field, id *ast.Ident) {
		last++
		if _, variadic := f.Type.(*ast.Ellipsis); !variadic || last == params && !spec.pure {
			return
		}
		p := f.Type.Pos()
		if id != nil {
			p = id.Pos()
		}
		if spec.pure {
			bad(p, "pure members cannot have variadic arguments")
		} else {
			bad(p, "only the last argument can be variadic")
		}
	})
	if spec.pure {
		if results != 1 {
			bad(at, "for now, pure functions must have exactly one result argument")
		}
		if fn.Body != nil {
			body := slices.DeleteFunc(slices.Clone(fn.Body.List), func(s ast.Stmt) bool { _, empty := s.(*ast.EmptyStmt); return empty })
			var r *ast.ReturnStmt
			if len(body) == 1 {
				r, _ = body[0].(*ast.ReturnStmt)
			}
			if r == nil || len(r.Results) != 1 {
				bad(fn.Body.Pos(), "the body of a pure function is a single return with a pure expression")
			} else if !c.pure(r.Results[0], true) {
				bad(r.Results[0].Pos(), "expected a pure expression without permissions")
			}
		}
		for _, q := range spec.clauses {
			switch {
			case q.kind == "ensures" && !c.pure(q.expr, true):
				bad(q.expr.Pos(), "expected a pure expression without permissions")
			case q.kind == "preserves":
				bad(q.expr.Pos(), "pure functions cannot have preserves clauses")
			}
		}
	}
	if fn.Recv == nil && fn.Name.Name == "main" && (params != 0 || results != 0) {
		bad(at, "func main must have no arguments and no return values")
	}
	if spec.pure || n.ghost {
		for _, m := range spec.measures {
			if m.cond != nil {
				bad(m.pos, "conditional termination measures are not allowed on ghost or pure functions")
			}
		}
	}
}

// specification checks the clauses of a function, a loop or an outline.
func (c *feCheck) specification(sc *feScope, s *feSpec) bool {
	old, pre := c.ghost, c.pre
	c.ghost = true
	defer func() { c.ghost, c.pre = old, pre }()
	ok := true
	for _, q := range s.clauses {
		c.pre = q.kind == "requires"
		had := len(c.issues)
		t := c.expr(sc, q.expr, nil)
		c.pre = pre
		ok = ok && !feBad(t) && had == len(c.issues)
	}
	for _, m := range s.measures {
		for _, e := range m.tuple {
			ok = !feBad(c.expr(sc, e, nil)) && ok
		}
		if m.cond != nil {
			ok = !feBad(c.expr(sc, m.cond, nil)) && ok
		}
	}
	if !ok {
		return false
	}
	had := len(c.issues)
	conditional := 0
	for _, q := range s.clauses {
		c.assertion(q.expr)
	}
	for _, m := range s.measures {
		for _, e := range m.tuple {
			if !feComparableType(c.typeOf(e)) {
				c.report(e.Pos(), "%s is not comparable", c.typeOf(e))
			}
			if !c.pure(e, false) {
				c.report(e.Pos(), "expected a pure expression")
			}
		}
		if m.cond != nil {
			conditional++
			if c.assertion(m.cond); !c.pure(m.cond, true) {
				c.report(m.cond.Pos(), "expected a pure expression without permissions")
			}
		}
	}
	if len(s.measures) > 1 {
		if conditional != len(s.measures) {
			c.report(s.pos, "a specification has one termination measure, or several conditional ones")
		}
		c.refuse(s.pos, "several termination measures")
	}
	if s.opaque && !s.pure {
		c.report(s.pos, "opaque can only be used in combination with pure")
	}
	return had == len(c.issues)
}

// assertion is assignableToSpec: a Boolean or an assertion without effects.
func (c *feCheck) assertion(e ast.Expr) bool {
	had := len(c.issues)
	if t := c.typeOf(e); !feAssignable(t, feAssert) {
		c.report(e.Pos(), "%s is not assignable to assertion", t)
	}
	if !c.pure(e, false) {
		c.report(e.Pos(), "expected a pure expression")
	}
	return had == len(c.issues)
}

// err is nil if the file has no type error.
func (c *feCheck) err() error {
	if len(c.issues) == 0 {
		return nil
	}
	return &RawTypeErrors{issues: slices.Clone(c.issues)}
}

func feSameLine(a, b RawTypeDiagnostic) bool {
	return a.Position.Filename == b.Position.Filename && a.Position.Line == b.Position.Line
}
