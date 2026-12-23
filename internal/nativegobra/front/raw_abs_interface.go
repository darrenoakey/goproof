package front

import (
	"go/ast"
	"go/token"
	"maps"
	"slices"
)

// Interfaces, the types that implement them, and implementation proofs, after
// Implements.scala, MemberResolution.scala, AdvancedMemberSet.scala, the
// interface cases of TypeTyping.scala, and wellImplementationProofs in
// GhostMemberTyping.scala. As in raw_abs_typing.go, what is not modelled exactly
// refuses the file.

// absInterface is one interface type. Its members are looked up only when all
// types are declared, since an interface may embed a later one.
type absInterface struct {
	c        *feCheck
	node     *ast.InterfaceType
	own      []*absMember
	embedded []*absEmbedded
	set      map[string]absRanked // see all
	twice    []string
}

type absMember struct {
	field *ast.Field
	n     *feEntity
}

type absEmbedded struct {
	name string
	typ  *feType
}

// absRanked is a member with the number of embeddings that it was found under.
type absRanked struct {
	n    *feEntity
	rank int
}

// absNeed says that a type was used as an interface.
type absNeed struct {
	typ *feType
	itf *absInterface
}

// absWritten is a line T implements I that is well-formed.
type absWritten struct {
	absNeed
	member  *feMember
	methods []string
}

func absInterfaceType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := e.(*ast.InterfaceType)
	i := &absInterface{c: c, node: x}
	s := absTypes(c)
	s.interfaces = append(s.interfaces, i)
	for _, f := range x.Methods.List {
		if len(f.Names) == 0 {
			t := c.typ(sc, f.Type)
			if feBad(t) {
				return t
			}
			i.embedded = append(i.embedded, &absEmbedded{t.String(), t})
			continue
		}
		n := &feEntity{kind: "method", id: f.Names[0], ghost: c.f.ghost[f], spec: c.f.specs[f]}
		c.uses[n.id] = n
		params := &ast.FieldList{}
		if p, ok := f.Type.(*feForm); ok {
			n.kind, n.ghost = "pred", true
			// Folding it is allowed: the dynamic type decides about the body.
			n.data = &absDeclared{}
			params = p.Type.(*ast.FuncType).Params
			absSignature(c, n, params)
		} else {
			n.fn = &ast.FuncDecl{Name: n.id, Type: f.Type.(*ast.FuncType)}
			c.signature(n)
		}
		i.own = append(i.own, &absMember{f, n})
	}
	return &feType{Kind: "interface", Itf: i}
}

// inner is the interface that is embedded, or nil if it is something else.
func (e *absEmbedded) inner() *absInterface {
	i, _ := feUnder(e.typ).Itf.(*absInterface)
	return i
}

// cyclic reports whether embeddings lead from i back to a name on their path.
func (i *absInterface) cyclic(path []string) bool {
	for _, e := range i.embedded {
		if slices.Contains(path, e.name) {
			return true
		}
		if in := e.inner(); in != nil && in.cyclic(append(slices.Clip(path), e.name)) {
			return true
		}
	}
	return false
}

// all is the method set with the predicates. twice names what two embedded
// interfaces provide at the same depth.
func (i *absInterface) all() (map[string]absRanked, []string) {
	if i.set != nil {
		return i.set, i.twice
	}
	if i.cyclic(nil) {
		// Reported by absInterfaceBodies; members of it are not looked at.
		return map[string]absRanked{}, nil
	}
	set := map[string]absRanked{}
	twice := map[string]bool{}
	add := func(name string, m absRanked) {
		had, ok := set[name]
		if ok && had.rank == m.rank {
			twice[name] = true
		}
		if !ok || m.rank <= had.rank {
			set[name] = m
		}
	}
	for _, m := range i.own {
		add(m.n.id.Name, absRanked{m.n, 0})
	}
	for _, e := range i.embedded {
		in := e.inner()
		if in == nil {
			i.c.refuse(i.node.Pos(), "an embedded type that is not an interface")
			continue
		}
		members, inside := in.all()
		for _, name := range inside {
			twice[name] = true
		}
		for _, name := range slices.Sorted(maps.Keys(members)) {
			add(name, absRanked{members[name].n, members[name].rank + 1})
		}
	}
	i.set, i.twice = set, slices.Sorted(maps.Keys(twice))
	return i.set, i.twice
}

func (i *absInterface) member(name string) *feEntity {
	set, _ := i.all()
	return set[name].n
}

// same is the case of identicalTypes for interfaces.
func (i *absInterface) same(other feInterface) bool {
	j, ok := other.(*absInterface)
	if !ok {
		return false
	}
	if i == j {
		return true
	}
	a, _ := i.all()
	b, _ := j.all()
	if len(a) != len(b) {
		return false
	}
	for name, m := range a {
		if n, ok := b[name]; !ok || !feSame(m.n.typ, n.n.typ) {
			return false
		}
	}
	for name, m := range a {
		if m.n != b[name].n && m.n.kind == "method" {
			// One type for Gobra, but with two contracts, and no proof is asked for
			// where one is used as the other. absProofs refuses the file.
			absTypes(i.c).alike = true
		}
	}
	return true
}

// implemented reports whether t implements the interface as far as signatures
// tell, and records that a proof is needed. It is the case of assignableTo.
func (i *absInterface) implemented(t *feType) bool {
	if t.Kind == "nil" {
		return true
	}
	if i.missing(t) != "" {
		return false
	}
	i.demand(t)
	return true
}

func (i *absInterface) demand(t *feType) {
	set, _ := i.all()
	s := absTypes(i.c)
	if len(set) != 0 && !slices.ContainsFunc(s.needs, func(n absNeed) bool { return n.itf == i && feSame(n.typ, t) }) {
		s.needs = append(s.needs, absNeed{t, i})
	}
}

// missing says why t does not implement the interface, or "".
func (i *absInterface) missing(t *feType) string {
	if !absKeepsIdentity(t, nil) {
		return "the type " + t.String() + " is not supported for interfaces"
	}
	set, _ := i.all()
	for _, name := range slices.Sorted(maps.Keys(set)) {
		want := set[name].n
		if want.kind == "pred" {
			continue // a type need not have the predicates; see absLast
		}
		got := absMemberOf(i.c, t, name)
		switch {
		case got == nil:
			return t.String() + " has no member with name " + name
		case got.kind != "method":
			i.c.refuse(want.id.Pos(), "a method and a predicate with one name")
			return "undecided"
		case !feSame(i.c.signature(want), i.c.signature(got)):
			return "the member " + name + " has a different signature for implementation and interface"
		case got.ghost != want.ghost:
			return "the ghost declarations of " + name + " do not match"
		case got.spec.pure != want.spec.pure:
			return "the pure annotations of " + name + " do not match"
		}
	}
	return ""
}

// absMemberOf finds a method or a predicate that a value of type t has when
// its address is not known (nonAddressableMethodSet, MemberResolution.scala:272-280).
// Of two depths the smaller one wins, whatever has the member there
// (AdvancedMemberSet.scala:28-37).
func absMemberOf(c *feCheck, t *feType, name string) *feEntity {
	if u := feUnder(t); u.Kind == "interface" {
		return u.Itf.(*absInterface).member(name)
	}
	if t.Kind == "gpointer" {
		feOutside("members of a ghost pointer")
	}
	pointer := t.Kind == "pointer"
	if n := absPredicateOf(c, t, name); n != nil && (pointer || !n.data.(*absDeclared).pointer) {
		return n
	}
	n, path := c.method(t, name)
	switch {
	case n == nil:
		if absEmbeds(c, t, name, nil) {
			feOutside("a member %s that %s may have from an embedded field", name, t)
		}
		return nil
	case n.fn.Recv == nil:
		feOutside("a method of an embedded interface")
	case len(path) != 0 && tyInsideBefore(c, t, name, path):
		feOutside("a promoted method %s next to one of an embedded interface", name)
	case len(path) != 0:
		return n // upstream takes a promoted method whatever its receiver is
	case tyGhostReceiver(n): // in the set of neither t nor *t (MemberResolution.scala:264-281)
		return absNotOwn(c, t, name)
	}
	if _, needs := feUnparen(n.fn.Recv.List[0].Type).(*ast.StarExpr); needs && !pointer {
		return absNotOwn(c, t, name)
	}
	return n
}

// absNotOwn is absMemberOf for a t whose own method of this name is not in the set. A
// promoted one is then, and c.method does not show it.
func absNotOwn(c *feCheck, t *feType, name string) *feEntity {
	if u := tyStep(t); u != nil {
		for _, f := range u.Fields {
			if f.Embedded && c.member(f.Type, name) != nil {
				feOutside("a promoted method %s behind one of %s that needs another receiver", name, t)
			}
		}
	}
	if tyFromInside(c, t, name) {
		feOutside("a member %s of an embedded field behind one of %s that needs another receiver", name, t)
	}
	return nil
}

// absEmbeds reports whether an embedded field may give t a member that is not looked
// up: any of an interface, or a predicate.
func absEmbeds(c *feCheck, t *feType, name string, seen []*feDecl) bool {
	if feIsPointer(t) {
		t = t.Elem
	}
	if t.Kind == "named" {
		if slices.Contains(seen, t.Decl) {
			return false
		}
		seen = append(slices.Clip(seen), t.Decl)
	}
	u := feUnder(t)
	if u.Kind != "struct" {
		return false
	}
	for _, f := range u.Fields {
		if f.Embedded && (feUnder(f.Type).Kind == "interface" || absPredicateOf(c, f.Type, name) != nil || absEmbeds(c, f.Type, name, seen)) {
			return true
		}
	}
	return false
}

// absKeepsIdentity is isIdentityPreservingType: == in Go is equality of values.
func absKeepsIdentity(t *feType, seen []*feDecl) bool {
	if t.Kind == "named" {
		if slices.Contains(seen, t.Decl) {
			return true
		}
		seen = append(slices.Clip(seen), t.Decl)
	}
	u := feUnder(t)
	switch u.Kind {
	case "nil", "bool", "string", "pointer", "gpointer", "slice", "gomap", "interface":
		return true
	case "array", "option", "seq", "set", "mset":
		return absKeepsIdentity(u.Elem, seen)
	case "struct":
		for _, f := range u.Fields {
			if f.Ghost || !absKeepsIdentity(f.Type, seen) {
				return false
			}
		}
		return true
	case "float32", "float64", "untypedfloat", "perm", "func", "chan", "pred", "assertion", "type":
		return false
	}
	if feIsInt(u) {
		return true
	}
	feOutside("whether values of type %s can be in an interface", t)
	return false
}

// ---- well-formed interfaces

// absInterfaceBodies checks each interface type and the contracts in it.
func absInterfaceBodies(c *feCheck) {
	s := absTypes(c)
	had := len(c.issues)
	declared := map[*ast.InterfaceType]bool{}
	for _, d := range c.f.file.Decls {
		if g, ok := d.(*ast.GenDecl); ok && g.Tok == token.TYPE {
			for _, sp := range g.Specs {
				if x, ok := sp.(*ast.TypeSpec).Type.(*ast.InterfaceType); ok {
					declared[x] = true
				}
			}
		}
	}
	for _, i := range s.interfaces {
		if i.cyclic(nil) {
			c.report(i.node.Pos(), "invalid recursive interface")
			continue
		}
		_, twice := i.all()
		for _, name := range twice {
			c.report(i.node.Pos(), "the interface has member %s more than once", name)
		}
		inherited := map[string]bool{}
		for _, e := range i.embedded {
			if in := e.inner(); in != nil {
				set, _ := in.all()
				for name, m := range set {
					inherited[name] = inherited[name] || m.n.kind == "method"
				}
			}
		}
		for _, m := range i.own {
			if m.n.kind == "method" {
				i.method(m, inherited, declared[i.node])
			}
		}
	}
	s.broken = len(c.issues) - had
}

// absRegular reports whether n is a member of the package that comes before the members
// of an interface. Constructors and domain functions, which are not declared with a
// specification of their own, come after them (latePackageLevelDefinitions,
// NameResolution.scala:290-318).
func absRegular(c *feCheck, n *feEntity) bool {
	switch {
	case n == nil || n.kind == "constructor":
		return false
	case n.kind == "func":
		return c.f.specs[n.fn] != nil
	}
	return true
}

// absNamesIn is every name in the clauses and measures of a contract, sorted. Only these
// are looked up: a question about any other name could refuse the file for nothing.
func absNamesIn(c *feCheck, spec *feSpec) []string {
	names := map[string]bool{}
	see := func(e ast.Expr) {
		if e == nil {
			return
		}
		c.f.feWalk(e, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok {
				names[id.Name] = true
			}
			return true
		})
	}
	for _, q := range spec.clauses {
		see(q.expr)
	}
	for _, q := range spec.measures {
		for _, e := range q.tuple {
			see(e)
		}
		see(q.cond)
	}
	return slices.Sorted(maps.Keys(names))
}

func (i *absInterface) method(m *absMember, inherited map[string]bool, declared bool) {
	c, spec, at := i.c, m.n.spec, absAt(i.c, m.field)
	if inherited[m.n.id.Name] {
		c.report(at, "interface redeclares embedded method %s", m.n.id.Name)
	}
	if spec.opaque {
		if !declared {
			c.refuse(at, "an opaque method in an interface without a name")
		}
		c.report(at, "interface method signatures cannot be opaque")
	}
	for _, q := range spec.measures {
		if q.wildcard {
			c.report(q.pos, "wildcard termination measures are not allowed in the specifications of interface methods")
		}
		if q.cond != nil && (m.n.ghost || spec.pure) {
			c.report(q.pos, "conditional termination measures are not allowed on ghost or pure methods")
		}
	}
	// The contract sees the members of the interface without a receiver, behind the names
	// of the package and of imports with a dot (NameResolution.scala:402-448).
	c.open()
	defer c.close()
	set, _ := i.all()
	for _, name := range absNamesIn(c, spec) {
		member, ok := set[name]
		if !ok || absRegular(c, c.pkg[name]) {
			continue
		}
		if feForeign[name] || feBasic(name) != nil { // a predeclared name (:168-184), T77
			c.refuse(at, "the predeclared name %s in a contract of an interface that has a member with it", name)
			continue
		}
		if n := c.unqualified(name); n != nil {
			c.env.names[name] = n // before a constructor of the package, which lookup has first
			continue
		}
		c.env.names[name] = member.n
	}
	ft := m.field.Type.(*ast.FuncType)
	sc := &feScope{}
	absScope(c, sc, []*ast.FieldList{ft.Params, ft.Results}, []string{"param", "result"}, m.n.ghost, func(bool) {
		c.specification(sc, spec)
	})
}

// ---- implementation proofs

func absProofBodies(c *feCheck) {
	s := absTypes(c)
	absMembers(c, "implements", func(m *feMember) {
		sc := &feScope{}
		sub, super := c.typ(sc, m.Types[0]), c.typ(sc, m.Types[1])
		if feBad(sub) || feBad(super) {
			return
		}
		if feUnder(super).Kind != "interface" {
			c.report(m.Pos(), "%s is not an interface", super)
			return
		}
		itf := feUnder(super).Itf.(*absInterface)
		if itf.cyclic(nil) {
			return // reported, and absLast refuses a file with more than that
		}
		why := ""
		c.guarded(m.Pos(), func() *feType { why = itf.missing(sub); return feNoResult })
		if why != "" {
			c.report(m.Pos(), "%s does not implement the interface %s: %s", sub, super, why)
			return
		}
		itf.demand(sub)
		methods, _ := m.Extra.([]*ast.FuncDecl)
		aliases := map[string]bool{}
		for _, a := range m.Aliases {
			aliases[a.name.Name] = true
			absAlias(c, sub, itf, a)
		}
		if name := absUndefined(c, sub, itf, aliases); name != "" {
			c.report(m.Pos(), "predicate %s is not defined for type %s", name, sub)
		}
		proof := absWritten{absNeed: absNeed{sub, itf}, member: m}
		for _, d := range methods {
			absProofMethod(c, sub, itf, d)
			proof.methods = append(proof.methods, d.Name.Name)
		}
		s.proofs = append(s.proofs, proof)
	})
}

// absAlias checks pred P := Q in a written proof. Q is a predicate without a
// receiver, whose first parameter is the implementing type.
func absAlias(c *feCheck, sub *feType, itf *absInterface, a feAlias) {
	want := itf.member(a.name.Name)
	if want == nil || want.kind != "pred" {
		c.report(a.name.Pos(), "%s is not a predicate of the interface", a.name.Name)
		return
	}
	c.uses[a.name] = want
	got := c.expr(&feScope{}, a.value, nil)
	if feBad(got) || feBad(want.typ) {
		return
	}
	id, ok := feUnparen(a.value).(*ast.Ident)
	if !ok || c.uses[id] == nil || c.uses[id].kind != "pred" {
		c.report(a.value.Pos(), "the right-hand side must be a predicate without a receiver")
		return
	}
	if !feSameAll(got.Args, append([]*feType{sub}, want.typ.Args...)) {
		c.report(a.value.Pos(), "%s has another signature than the predicate %s of the interface", got, a.name.Name)
	}
}

// absUndefined is a predicate of the interface that the type does not have.
// aliases are the names that a written proof defines.
func absUndefined(c *feCheck, t *feType, itf *absInterface, aliases map[string]bool) string {
	set, _ := itf.all()
	for _, name := range slices.Sorted(maps.Keys(set)) {
		if set[name].n.kind == "pred" && !aliases[name] && absMemberOf(c, t, name) == nil {
			return name
		}
	}
	return ""
}

// absProofMethod checks one method of a written proof. The rules about the shape
// of its body are followed as far as accepting goes; a body that looks wrong
// refuses the file.
func absProofMethod(c *feCheck, sub *feType, itf *absInterface, d *ast.FuncDecl) {
	spec := c.f.specs[d]
	n := &feEntity{kind: "method", id: d.Name, fn: d, spec: spec}
	c.uses[d.Name] = n
	recv := c.typ(&feScope{fn: d}, d.Recv.List[0].Type)
	sig := c.signature(n)
	if feBad(recv) || feBad(sig) {
		return
	}
	if !feSame(recv, sub) {
		c.refuse(d.Pos(), "an implementation proof with another receiver")
		return
	}
	want, impl := itf.member(d.Name.Name), absMemberOf(c, sub, d.Name.Name)
	if want == nil || want.kind != "method" || impl == nil {
		c.refuse(d.Pos(), "an implementation proof of something that is not a method of the interface")
		return
	}
	results := 0
	feParams(d.Type.Results, func(*ast.Field, *ast.Ident) { results++ })
	if !feSame(sig, want.typ) || spec.pure != want.spec.pure || d.Body == nil || spec.pure && results != 1 || !absProofShape(d, spec.pure) {
		c.refuse(d.Pos(), "this form of an implementation proof")
		return
	}
	c.function(d)
}

// absProofShape reports whether a body is of a form that upstream surely
// accepts: fold, unfold, assert and refute around one call of the same method on
// the same arguments, the result of which is what the proof returns.
func absProofShape(d *ast.FuncDecl, pure bool) bool {
	var names, results []string
	list := func(l *ast.FieldList, out *[]string) bool {
		ok := true
		feParams(l, func(_ *ast.Field, id *ast.Ident) {
			if ok = ok && id != nil && id.Name != "_"; ok {
				*out = append(*out, id.Name)
			}
		})
		return ok
	}
	if !list(d.Recv, &names) || !list(d.Type.Params, &names) {
		return false
	}
	named := list(d.Type.Results, &results)
	isName := func(e ast.Expr, name string) bool {
		id, ok := feUnparen(e).(*ast.Ident)
		return ok && id.Name == name
	}
	isCall := func(e ast.Expr) bool {
		x, ok := feUnparen(e).(*ast.CallExpr)
		if !ok || x.Ellipsis.IsValid() || len(x.Args) != len(names)-1 {
			return false
		}
		sel, ok := feUnparen(x.Fun).(*ast.SelectorExpr)
		if !ok || sel.Sel.Name != d.Name.Name || !isName(sel.X, names[0]) {
			return false
		}
		for i, a := range x.Args {
			if !isName(a, names[i+1]) {
				return false
			}
		}
		return true
	}
	stmts := slices.DeleteFunc(slices.Clone(d.Body.List), func(s ast.Stmt) bool { _, empty := s.(*ast.EmptyStmt); return empty })
	if pure {
		if len(stmts) != 1 {
			return false
		}
		r, ok := stmts[0].(*ast.ReturnStmt)
		if !ok || len(r.Results) != 1 {
			return false
		}
		e := feUnparen(r.Results[0])
		for {
			f, ok := e.(*feForm)
			if !ok || f.Op != "unfolding" {
				return isCall(e)
			}
			e = feUnparen(f.Args[1])
		}
	}
	calls := 0
	for i, s := range stmts {
		switch x := s.(type) {
		case *feStmt:
			switch x.Op {
			case "fold", "unfold", "assert", "refute":
				continue
			}
			return false
		case *ast.ExprStmt:
			if d.Type.Results != nil && len(d.Type.Results.List) != 0 || !isCall(x.X) {
				return false
			}
			calls++
		case *ast.AssignStmt:
			if x.Tok != token.ASSIGN || len(x.Rhs) != 1 || !isCall(x.Rhs[0]) || !named || len(results) != len(x.Lhs) {
				return false
			}
			for j, l := range x.Lhs {
				if !isName(l, results[j]) {
					return false
				}
			}
			calls++
		case *ast.ReturnStmt:
			if i != len(stmts)-1 || len(x.Results) > 1 || len(x.Results) == 1 && !isCall(x.Results[0]) {
				return false
			}
			calls += len(x.Results)
		default:
			return false
		}
	}
	return calls == 1
}

// absLast is wellImplementationProofs. It runs after everything else, and only
// looks at a file without errors.
func absLast(c *feCheck) {
	absCloses(c)
	absClosures(c)
	s := absTypes(c)
	if s.broken != 0 && s.broken != len(c.issues) {
		// What upstream reports about the uses of an ill-formed interface is not
		// modelled.
		c.refuse(c.f.file.Pos(), "an ill-formed interface together with other errors")
	}
	if len(c.issues) != 0 || c.refused != nil {
		return
	}
	type pair struct{ impl, spec *feEntity }
	proved := map[pair]bool{}
	var doubled []*absInterface
	for _, n := range s.needs {
		count := 0
		for _, p := range s.proofs {
			if p.itf != n.itf || !feSame(p.typ, n.typ) {
				continue
			}
			if count++; count > 1 {
				doubled = append(doubled, n.itf)
				continue
			}
			for _, name := range p.methods {
				k := pair{absMemberOf(c, p.typ, name), p.itf.member(name)}
				if proved[k] {
					c.refuse(p.member.Pos(), "a method with two implementation proofs")
				}
				proved[k] = true
			}
		}
		if count == 0 && absUndefined(c, n.typ, n.itf, nil) != "" {
			// The error is about the whole package; where it is reported is not
			// known here.
			c.refuse(n.itf.node.Pos(), "a required implementation proof that cannot be generated")
		}
	}
	if len(doubled) != 0 {
		if len(doubled) > 1 {
			c.refuse(doubled[0].node.Pos(), "several types with two implementation proofs")
		}
		c.report(doubled[0].node.Pos(), "there is more than one proof for a type implementing this interface")
		return
	}
	reported := map[*feEntity]bool{}
	for _, n := range s.needs {
		set, _ := n.itf.all()
		for _, name := range slices.Sorted(maps.Keys(set)) {
			want, impl := set[name].n, absMemberOf(c, n.typ, name)
			if want.kind != "method" || len(want.spec.measures) == 0 || impl == nil || feUnder(n.typ).Kind == "interface" {
				continue
			}
			if len(impl.spec.measures) == 0 && !reported[impl] {
				reported[impl] = true
				c.report(impl.spec.pos, "%s implements an interface method that terminates, but has no termination measure", name)
			}
		}
	}
}
