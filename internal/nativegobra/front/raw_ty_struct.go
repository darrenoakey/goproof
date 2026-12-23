package front

import (
	"go/ast"
	"maps"
	"slices"
)

// Typing of struct types and of their members, lane types. Not compiled.
//
// Registering type:struct takes the struct over from the core (raw_fe_walk.go
// structure): a lane's handler is run after the core has typed every field and
// returns the type in its place. The core keeps two checks that upstream also
// places on the struct type, "invalid recursive struct" and "a field with a
// pointer to a pointer" (raw_fe_check.go structs); this file does not repeat
// them. What it adds is what the core leaves out: embedded members, a name that
// promotion makes ambiguous, and field selection through embedding.
//
// The member rule is MemberResolution.scala:47-66 with AdvancedMemberSet:
// the members of a struct are its fields and embedded members at depth 0, and
// those promoted through an embedded member at depth 1, 2, ...; when a name is
// found at two depths the shallower wins, and at one depth it is a duplicate,
// reported "type T has member N more than once" at the struct type
// (AdvancedMemberSet.scala:80-83, TypeTyping.scala:119).

func init() {
	feAddTyping("types", feTyping{
		Types: map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType{
			// *ast.StructType; a ghost struct is the frontend's.
			"type:struct": tyStructType,
		},
		Exprs: map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType{
			// x.f. AmbiguityResolution.scala:81-84; the core's selection runs
			// this before its own flat lookup, after it has asked for a method.
			"sel": tySelection,
		},
		// A method that a named type has only through an embedded field. The core
		// asks for it when the type declares none of that name itself
		// (raw_fe_walk.go method). It is the same walk as a promoted field.
		Member: tyMember,
		// Members from embedded interfaces, embedded predicates, and methods of ghost
		// pointers, which the core does not know.
		Select: tySelect,
		// Checks that need every type of the file, in signatures and in bodies
		// as well as in members: a duplicate member of a struct, and the key of
		// a map. Bodies runs after every function is typed; Resolve ran before,
		// so a map first written in a signature or a body was never seen
		// (review T9, T10, T39).
		Bodies: tyResolve,
	})
}

// tyEmbeddedName is the name of an embedded field: the name of its type, as Go
// and extractMemberName (AdvancedMemberSet.scala:98) give it. T, *T and pkg.T
// all embed under T.
func tyEmbeddedName(typ ast.Expr) (string, bool) {
	switch x := feUnparen(typ).(type) {
	case *ast.Ident:
		return x.Name, true
	case *ast.StarExpr:
		return tyEmbeddedName(x.X)
	case *ast.SelectorExpr:
		return x.Sel.Name, true
	}
	return "", false
}

// tyStructType is struct{...}: TypeTyping.scala:222-237 structSymbType.
//
//	val clauses = t.clauses.foldLeft(ListMap()) {
//	  case (prev, x: PFieldDecls) => prev ++ makeFields(x, areFieldsGhost = false)
//	  case (prev, PExplicitGhostStructClause(x: PFieldDecls)) => prev ++ makeFields(x, areFieldsGhost = true)
//	  case (prev, x: PEmbeddedDecl) => prev ++ makeEmbedded(x, isEmbeddedGhost = false)
//	  case (prev, PExplicitGhostStructClause(x: PEmbeddedDecl)) => prev ++ makeEmbedded(x, isEmbeddedGhost = true)
//	}
//
// in declaration order. An embedded member is a field named by its type.
// wellDefStructType (108-121) then adds "embeddings cannot be ghost in a
// non-ghost struct" and structMemberSet(..).errors(t).
func tyStructType(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.StructType)
	t := &feType{Kind: "struct"}
	for _, f := range x.Fields.List {
		ft := tyOperand(c, f.Type)
		if ft == feUnknown {
			return feUnknown
		}
		ghost := c.f.ghost[f]
		if len(f.Names) == 0 {
			if ghost {
				c.report(f.Pos(), "embeddings cannot be ghost in a non-ghost struct")
				return feInvalid
			}
			name, ok := tyEmbeddedName(f.Type)
			if !ok {
				c.refuse(f.Pos(), "an embedded field of this form")
				return feUnknown
			}
			t.Fields = append(t.Fields, feFieldType{Name: name, Type: ft, Embedded: true})
			continue
		}
		for _, id := range f.Names {
			t.Fields = append(t.Fields, feFieldType{Name: id.Name, Type: ft, Ghost: ghost})
		}
	}
	// A duplicate member is not reported here: a type declared further down
	// has no Under yet while collect runs in source order, and feInvalid would
	// pass for comparable and for no struct. tyResolve runs the check when all
	// types are known (review T9).
	return t
}

// tySet is the member set of one struct, as AdvancedMemberSet keeps it: per
// name, the rank (depth) of the member it keeps and the names that are
// duplicates (:13-26). union (:26-40) keeps the member of the lower rank and
// marks the name a duplicate when the two ranks are equal; duplicates are
// carried through every union and never dropped. So a member hidden inside an
// embedded type never counts: when A's set is unioned into S's, a name A has
// at its own depth has already won over the same name promoted into A, and
// only the winner comes at depth+1 (review T40: S{A; B}, A{C; x}, B{D}, C{x},
// D{x} has C.x hidden by A.x, so only D.x reaches S, and there is no
// duplicate).
//
// Fields and embedded members are one set; methods are another, never mixed
// (tryDotLookup asks for a method at any depth before a field,
// MemberResolution.scala:346-372). Each set is unioned on its own. "type T
// has member N more than once" (AdvancedMemberSet.errors, :80-83) is reported
// by wellDefStructType at the struct for both (TypeTyping.scala:119).
type tySet struct {
	rank map[string]int  // name -> the depth kept
	dups map[string]bool // names that are duplicates, wherever they arose
}

func tyNewSet() *tySet { return &tySet{rank: map[string]int{}, dups: map[string]bool{}} }

// init is AdvancedMemberSet.init (:98-125): the members of one struct at depth
// 0, a name two of them share already a duplicate.
func (s *tySet) init(names []string) {
	count := map[string]int{}
	for _, n := range names {
		if _, had := s.rank[n]; !had {
			s.rank[n] = 0
		}
		count[n]++
	}
	for n, k := range count {
		if k > 1 {
			s.dups[n] = true
		}
	}
}

// union is AdvancedMemberSet.union (:26-40): other's members at rank+depth in
// this set; the lower rank wins, equal ranks make a duplicate.
func (s *tySet) union(other *tySet, depth int) {
	for n, r := range other.rank {
		r += depth
		mine, had := s.rank[n]
		switch {
		case !had:
			s.rank[n] = r
		case r < mine:
			s.rank[n] = r
		case r == mine:
			s.dups[n] = true
		}
	}
	for n := range other.dups {
		s.dups[n] = true
	}
}

// tyTwice is the member sets of t (MemberResolution.scala:241-260). For each
// embedded member, what its type has itself is united with what is promoted into
// that type, and only then promoted by one; the results are united among
// themselves (:248-252). The order matters twice:
//
//   - A member hidden inside an embedded type never leaves it, neither a field nor
//     a method (review T40). S{A; B}, A{C} with a method m of A, B{D}, and m of C and
//     of D: only D's m comes to S from B, at depth 2, and A's own at depth 1.
//   - A duplicate among the promoted members stays one, although the struct's own
//     member of that name wins the lookup: E{v; A; B}, A{v}, B{v} (review T10).
//
// fields has the struct's own fields too (structMemberSet, :66). methods has only
// those that are promoted into t: a method of t itself belongs to its name, and the
// caller has that. seen holds the structs on the chain; a recursive one is the
// core's report.
func tyTwice(c *feCheck, t *feType, seen map[*feType]bool) (fields, methods *tySet) {
	fields, methods = tyNewSet(), tyNewSet()
	u := tyStep(t)
	if u == nil || seen[u] {
		return fields, methods
	}
	seen[u] = true
	defer delete(seen, u)
	promoted := tyNewSet()
	var names []string
	for _, f := range u.Fields {
		names = append(names, f.Name)
		if !f.Embedded {
			continue
		}
		pf, pm := tyTwice(c, f.Type, seen)
		promoted.union(pf, 1)
		own := tyNewSet()
		inner := feSingle(f.Type)
		if inner != nil && feIsPointer(inner) {
			inner = feSingle(inner.Elem)
		}
		if inner != nil && inner.Kind == "named" {
			// receiverSet: the methods and the predicates of the type
			// (MemberResolution.scala:199-200, review T52).
			own.init(slices.Concat(tyPromotable(c, inner.Decl), slices.Collect(maps.Keys(absTypes(c).preds[inner.Decl]))))
		}
		// An interface has its own members and those it embeds, unless it is behind a
		// pointer (:252-257). What it has twice stays so.
		var itf *absInterface
		if in := feUnder(feSingle(f.Type)); in != nil {
			itf, _ = in.Itf.(*absInterface)
		}
		if itf != nil {
			members, twice := itf.all()
			in := tyNewSet()
			for name, m := range members {
				in.rank[name] = m.rank
			}
			for _, name := range twice {
				in.dups[name] = true
			}
			own.union(in, 0)
		}
		own.union(pm, 0)
		methods.union(own, 1)
	}
	fields.init(names)
	fields.union(promoted, 0)
	return fields, methods
}

// tyMemberTwice reports the first name, in member order, that is a duplicate
// in the field set or in the method set of the struct t.
func tyMemberTwice(c *feCheck, t *feType) (string, bool) {
	fields, methods := tyTwice(c, t, map[*feType]bool{})
	// Member order for the report: the struct's own members first, in
	// declaration order, then the promoted ones as they were met.
	u := tyStep(t)
	var order []string
	if u != nil {
		for _, f := range u.Fields {
			order = append(order, f.Name)
		}
	}
	for n := range fields.rank {
		order = append(order, n)
	}
	for n := range methods.rank {
		order = append(order, n)
	}
	for _, n := range order {
		if fields.dups[n] || methods.dups[n] {
			return n, true
		}
	}
	return "", false
}

// tyResolve runs from Bodies, after every function of the file has been typed
// (raw_fe_check.go feCheckFile), when c.types holds every type expression of
// the file: members, signatures and bodies. Resolve ran before the functions,
// so a map first written in a signature or a body was never seen (review T39).
// It walks every type expression the checker has typed and runs the two rules
// that look through a name to another type: the key of a map (TypeTyping.scala:57-60) and a
// duplicate member of a struct (TypeTyping.scala:119). A type expression is
// visited once, at its own node, so an unnamed struct type used twice is
// reported at each place, as upstream reports each PStructType.
func tyResolve(c *feCheck) {
	for e, t := range c.types {
		switch x := e.(type) {
		case *ast.MapType:
			tyMapKey(c, x, t)
		case *ast.StructType:
			tyStructMembers(c, x, t)
		}
	}
	// A method of gpointer[T] is in the method set of neither T nor *T, so neither has
	// it for an interface. The lane of interfaces takes it for one of T (REQUESTS 16).
	for _, n := range absTypes(c).needs {
		t := feSingle(n.typ)
		if t != nil && feIsPointer(t) {
			t = t.Elem
		}
		if t == nil || t.Kind != "named" {
			continue
		}
		for name, m := range c.methods[t.Decl] {
			if tyGhostReceiver(m) && n.itf.member(name) != nil {
				c.refuse(m.id.Pos(), "a method of a ghost pointer with the name of one that an interface asks for")
			}
		}
		// c.method does not see members of embedded interfaces. Where one may be
		// shallower than the method it finds, the proof could be about the wrong one
		// (REQUESTS 18).
		members, _ := n.itf.all()
		for name := range members {
			if m, path := c.method(t, name); m != nil && len(path) != 0 && tyInsideBefore(c, t, name, path) {
				c.refuse(m.id.Pos(), "a promoted method %s next to one of an embedded interface", name)
			}
		}
	}
}

// tyGhostReceiver reports whether the receiver of a method is a ghost pointer.
func tyGhostReceiver(m *feEntity) bool {
	if m.fn == nil || m.fn.Recv == nil || len(m.fn.Recv.List) == 0 {
		return false
	}
	f, ok := feUnparen(m.fn.Recv.List[0].Type).(*feForm)
	return ok && f.Op == "gpointer"
}

// tyPromotable is the names of the methods that a struct with the type d embedded has
// from it: those of d and *d. Those of gpointer[d] are left out on purpose, since nothing
// says that the struct is in ghost memory (pastPromotionsMethodSuffix,
// MemberResolution.scala:264-271).
func tyPromotable(c *feCheck, d *feDecl) (out []string) {
	for name, m := range c.methods[d] {
		if !tyGhostReceiver(m) {
			out = append(out, name)
		}
	}
	return out
}

// tyInside is the chains of embedded fields that lead to a member of this name in an
// embedded interface, or to a predicate of this name of any embedded type, in t or what it
// points to (MemberResolution.scala:199-200, 252-254, 266; review T63). They are the
// shortest ones. An interface whose members are not known counts too.
func tyInside(c *feCheck, t *feType, name string) []tyChain {
	return tyChains(t, func(e feFieldType) bool {
		in := feSingle(e.Type)
		if in == nil || feBad(in) {
			return false
		}
		if u := feUnder(in); u.Kind == "interface" {
			itf, ok := u.Itf.(*absInterface)
			return !ok || itf.cyclic(nil) || itf.member(name) != nil
		}
		return absPredicateOf(c, in, name) != nil
	})
}

// tyFromInside reports whether there is such a member. Nothing here says yet what it is, so
// the caller refuses it.
func tyFromInside(c *feCheck, t *feType, name string) bool { return len(tyInside(c, t, name)) != 0 }

// tyInsideBefore is tyFromInside where c.method has found a promoted method, with path the
// embedded fields that lead to it: whether a member from inside may be the one that counts,
// or a second one at the same depth. The method is at the depth len(path), and what is found
// inside at least at the length of its chain, since a member that an interface embeds is
// deeper still. So a strictly shorter path is that of the method (V3 of CROSS-inventory.md).
// With an empty path there is no promoted method, and any member from inside counts.
func tyInsideBefore(c *feCheck, t *feType, name string, path []string) bool {
	inside := tyInside(c, t, name)
	return len(inside) != 0 && (len(path) == 0 || len(path) >= len(inside[0]))
}

// tySelect is the Select hook. It has two parts.
//
// A member that tyInsideBefore finds is refused unless t itself has a method of that name.
// This comes before the core looks for a promoted method or a field: upstream takes the
// shallowest method or predicate, and a field only if there is none at any depth
// (MemberResolution.scala:346-372).
//
// Of x.m, where x is a ghost pointer or m has one as its receiver, the core knows *T and T
// as receivers, and would take a gpointer[T] for a T. The sets are nonAddressableMethodSet
// and addressableMethodSet (MemberResolution.scala:273-292):
//
//   - gpointer[T] has the methods of gpointer[T] and of T, and not those of *T;
//   - T and *T do not have those of gpointer[T].
//
// It gives nil for every other selection.
func tySelect(c *feCheck, sc *feScope, x *ast.SelectorExpr, base *feType) *feType {
	t, name := feSingle(base), x.Sel.Name // t is nil if x.X is a type
	if t == nil || feBad(t) {
		return nil
	}
	m, path := c.method(t, name)
	own := m != nil && len(path) == 0 && m.fn != nil && m.fn.Recv != nil
	ghost := t.Kind == "gpointer"
	wants, actual := false, false
	if own {
		wants = tyGhostReceiver(m)
		_, actual = feUnparen(m.fn.Recv.List[0].Type).(*ast.StarExpr)
	}
	in := own && !(ghost && actual) && !(!ghost && wants) // whether the set of t has m
	switch {
	case !in && tyInsideBefore(c, t, name, path):
		c.refuse(x.Pos(), "a member %s of an embedded interface, or an embedded predicate", name)
		return feUnknown
	case !own:
		return nil // no method, or a promoted one: tyMember leaves the others out
	case in && ghost && wants:
		c.uses[x.Sel] = m
		return c.signature(m)
	case in:
		return nil
	}
	// Not in the set. Something promoted with this name would be found instead.
	named := t
	if feIsPointer(t) {
		named = t.Elem
	}
	_, field := tyLookup(t, name)
	if other, _ := tyMember(c, named, name); other != nil || field {
		c.refuse(x.Pos(), "a promoted member with the name of a method for another kind of pointer")
		return feUnknown
	}
	c.report(x.Sel.Pos(), "got unknown identifier %s", name)
	return feInvalid
}

// tyMapKey is the part of TypeTyping.scala:57-60 that reads the key's type:
//
//	error(n, s"map key $key is not comparable", !comparableType(typeSymbType(key))) ++
//	error(n, s"map key $key can neither be a ghost struct nor contain ghost fields", isStructTypeWithGhostFields(..))
//
// both at the map type. It reports whether the key is good.
func tyMapKey(c *feCheck, x *ast.MapType, t *feType) bool {
	u := feUnder(feSingle(t))
	if u == nil || feBad(u) || u.Kind != "gomap" || feBad(u.Key) {
		return true // the key has a reported error, or the map was not typed
	}
	if !feComparableType(u.Key) {
		c.report(x.Pos(), "map key %s is not comparable", x.Key)
		return false
	}
	if tyGhostFields(u.Key) {
		c.report(x.Pos(), "map key %s can neither be a ghost struct nor contain ghost fields", x.Key)
		return false
	}
	return true
}

// tyStructMembers is structMemberSet(..).errors(t) ++ addressableMethodSet(..)
// .errors(t) at the struct (TypeTyping.scala:119): "type T has member N more
// than once", for fields and for methods.
func tyStructMembers(c *feCheck, x *ast.StructType, t *feType) {
	u := feUnder(feSingle(t))
	if u == nil || feBad(u) || u.Kind != "struct" {
		return
	}
	for _, f := range u.Fields {
		if feBad(f.Type) {
			return // a field has a reported error
		}
	}
	if name, dup := tyMemberTwice(c, u); dup {
		c.report(x.Pos(), "type %s has member %s more than once", u, name)
	}
}

// tySelection is x.f on a value. AmbiguityResolution.scala:80-84 resolves it to
// a field through the member set; a miss leaves the selector's name an
// UnknownEntity, which wellDefID reports at the name: "got unknown identifier
// x" (IdTyping.scala:23). The type is memberType(p.symb), the field's type.
//
// This handler runs for every x.f that is not a method: selection asks the
// method sets, own and promoted, before it asks a lane (raw_fe_walk.go). What
// it finds it returns; what is not a field is reported or refused HERE, never
// handed back as feUnknown in silence: selection returns this answer as it is
// (raw_fe_walk.go:567-569), so a bare feUnknown reached the caller without a
// refusal and the error was lost (review T5).
func tySelection(c *feCheck, sc *feScope, e ast.Expr) *feType {
	x := feUnparen(e).(*ast.SelectorExpr)
	base := c.typeOf(x.X)
	switch {
	case base == feInvalid:
		// The value's declaration has a reported error (000128-2: a failed
		// conversion gives its variable no type). Every parent of such a value
		// is skipped without a message: upstream makes the use unsafe
		// (IdTyping.scala:72-74 SingleLocalVariable, omitMessagesForUseLikeId
		// :36), and createWellDef runs no rule on an unsafe child. A selection
		// is the one exception, for its own reason: the selector is an
		// identifier node as well, it resolves to UnknownEntity on a type that
		// is not known, and wellDefID reports "got unknown identifier x" at
		// that NAME (IdTyping.scala:23). This is that report, at the name.
		c.report(x.Sel.Pos(), "got unknown identifier %s", x.Sel.Name)
		return feInvalid
	case base == feUnknown:
		return feUnknown
	}
	if f, found := tyLookup(base, x.Sel.Name); found {
		c.uses[x.Sel] = &feEntity{kind: "field", id: x.Sel, typ: f.Type, ghost: f.Ghost}
		return f.Type
	}
	// Not a field of this value. The kinds whose members are another lane's
	// are refused, with the core's own message (raw_fe_walk.go:576-578); every
	// other kind has no members at all, and the selector's name is an
	// UnknownEntity, which wellDefID reports at the name (IdTyping.scala:23).
	kind := c.kindOf(base)
	if kind == "gpointer" { // what it points to may have built-in members
		kind = feUnder(feUnder(feSingle(base)).Elem).Kind
	}
	switch kind {
	case "adt", "domain", "interface", "chan", "pred", "import":
		c.refuse(x.Pos(), "a member of %s", base)
		return feUnknown
	}
	c.report(x.Sel.Pos(), "got unknown identifier %s", x.Sel.Name)
	return feInvalid
}

// tyChain is one way to a member: the embedded fields that lead to it, in
// order from the struct itself. An empty chain is a member of the struct.
type tyChain []feFieldType

// tyStep reduces a type to the struct its members are read from, or nil: a
// named type to what it declares, one pointer taken off, as fieldSuffix does
// (MemberResolution.scala:51-53).
func tyStep(t *feType) *feType {
	u := feUnder(feSingle(t))
	if u == nil {
		return nil
	}
	if feIsPointer(u) {
		u = feUnder(u.Elem)
	}
	if u == nil || u.Kind != "struct" {
		return nil
	}
	return u
}

// tyChains is every chain of embedded fields that reaches a member of the name
// at the shallowest depth, in member order. The chain's last field is the
// embedding whose type has the member; the struct before it is the one that
// embeds it. A struct met twice on one chain stops that chain: a recursive
// struct is the core's report. nil if no depth has the member.
//
// has says whether an embedded field's type has the member. It is asked of
// each embedded field on its own, so two embeddings that both lead to the name
// at one depth give two chains: the duplicate of AdvancedMemberSet.union
// (:26-40). A chain at a deeper depth is never returned when a shallower one
// exists, as union keeps the lower rank.
func tyChains(t *feType, has func(e feFieldType) bool) (out []tyChain) {
	root := tyStep(t)
	if root == nil {
		return nil
	}
	type at struct {
		u     *feType
		chain tyChain
		seen  map[*feType]bool
	}
	current := []at{{root, tyChain{}, map[*feType]bool{root: true}}}
	for len(current) != 0 {
		var next []at
		for _, a := range current {
			for _, f := range a.u.Fields {
				if !f.Embedded {
					continue
				}
				chain := append(slices.Clone(a.chain), f)
				if has(f) {
					out = append(out, chain)
					continue // the member is on f's type; do not go past it
				}
				inner := tyStep(f.Type)
				if inner == nil || a.seen[inner] {
					continue
				}
				seen := make(map[*feType]bool, len(a.seen)+1)
				for k := range a.seen {
					seen[k] = true
				}
				seen[inner] = true
				next = append(next, at{inner, chain, seen})
			}
		}
		if len(out) != 0 {
			return out // the shallowest depth that has the member
		}
		current = next
	}
	return nil
}

// tyHasField reports whether the embedded field e has a field of the name,
// directly or through what e's named type declares.
func tyHasField(name string) func(e feFieldType) bool {
	return func(e feFieldType) bool {
		u := tyStep(e.Type)
		if u == nil {
			return false
		}
		for _, f := range u.Fields {
			if f.Name == name {
				return true
			}
		}
		return false
	}
}

// tyLookup finds a field by name: a member of the struct itself, else the
// shallowest promoted one (MemberResolution.scala:47-66). A name two members
// of one depth share was reported at the type (tyMemberTwice); the first is
// returned, as AdvancedMemberSet.lookup does.
func tyLookup(t *feType, name string) (feFieldType, bool) {
	if u := tyStep(t); u != nil {
		if f, own := tyOwnMember(u, name); own {
			return f, true // depth 0 shadows everything
		}
	}
	chains := tyChains(t, tyHasField(name))
	if len(chains) == 0 {
		return feFieldType{}, false
	}
	last := chains[len(chains)-1] // as in tyMember
	return tyOwnMember(tyStep(last[len(last)-1].Type), name)
}

// tyOwnMember is the member of that name of the struct itself. If it has two, which is an
// error at the struct, the later one counts, and an embedded one before a field
// (MemberResolution.scala:56, AdvancedMemberSet.scala:112; review T57).
func tyOwnMember(u *feType, name string) (out feFieldType, found bool) {
	for _, f := range u.Fields {
		if f.Name == name && (!found || f.Embedded || !out.Embedded) {
			out, found = f, true
		}
	}
	return out, found
}

// tyMember is the Member hook: a method that the named type t, given without a
// pointer, has only through an embedded field, with the names of the embedded
// fields that lead to it. The core has found that t declares none of the name
// itself (raw_fe_walk.go method). Methods are keyed by the receiver's named
// declaration (raw_fe_check.go collect), so an embedded field has the method
// when its type, or what it points to, is a named type that declares it.
//
// Upstream asks for a method at any depth before it looks for a field
// (MemberResolution.scala:346-372 tryDotLookup: tryMethodLikeLookup first,
// tryFieldLookup only if both method sets have none). So a field of the same
// name never competes with a method here, whatever the depths, and nothing is
// refused for it. Of two chains of the shallowest depth the later one counts, as
// union keeps it (AdvancedMemberSet.scala:26-40), and the struct reports the
// duplicate (tyMemberTwice reads methods too); a deeper chain is shadowed by a
// shallower one. nil if there is none.
func tyMember(c *feCheck, t *feType, name string) (*feEntity, []string) {
	// A method is keyed by the named type of its receiver, with one pointer
	// taken off (raw_fe_check.go collect). So take one pointer off the embedded
	// field's type and compare the type itself: feUnder would remove the name,
	// and no method was ever found (review T2).
	method := func(e feFieldType) *feEntity {
		inner := feSingle(e.Type)
		if inner == nil {
			return nil
		}
		if feIsPointer(inner) {
			inner = feSingle(inner.Elem)
		}
		if inner == nil || inner.Kind != "named" {
			return nil
		}
		if m := c.methods[inner.Decl][name]; m != nil && !tyGhostReceiver(m) {
			return m
		}
		return nil // one with a ghost pointer as receiver is not promoted (:264-271)
	}
	chains := tyChains(t, func(e feFieldType) bool { return method(e) != nil })
	if len(chains) == 0 {
		return nil, nil
	}
	// Two at the shallowest depth are an error at the struct (tyStructMembers), and only
	// there: union keeps the later one, and the selection finds it (review T10).
	last := chains[len(chains)-1]
	m := method(last[len(last)-1])
	path := make([]string, len(last))
	for i, e := range last {
		path[i] = e.Name
	}
	return m, path
}
