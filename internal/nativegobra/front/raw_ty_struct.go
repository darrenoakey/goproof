package front

import (
	"go/ast"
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

// tyTwice is "type T has member N more than once" (AdvancedMemberSet.errors,
// :80-83), reported by wellDefStructType at the struct for the member set and
// again for the method set (TypeTyping.scala:119).
//
// union (:26-40) keeps, per name, the member of the lower depth, and marks the
// name a duplicate when the two depths are equal; duplicates are carried
// through every union and never dropped. So a duplicate is two members of one
// name at ONE depth, counted over ALL depths: two promoted copies remain a
// duplicate even when the struct's own field of that name wins the lookup.
// This is upstream's rule and not Go's.
//
// Fields and embedded members are one set; methods are another. The two are
// never mixed (tryDotLookup asks for a method at any depth before a field,
// MemberResolution.scala:346-372), so a field and a method of one name is no
// duplicate. Each set is checked on its own, and a duplicate of either is an
// error at the struct, whether or not anything selects it.
//
// This runs in Resolve (feAddTyping's Resolve hook), where every named type of
// the file has its Under: a type declared further down is still feInvalid while
// collect runs in source order (review T9).
// tyTwice is the member set of one struct, as AdvancedMemberSet keeps it: per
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

// tyTwice is the member set of t: its own members at depth 0, and those of
// each embedded member unioned in at depth 1, each computed the same way
// (pastPromotions, MemberResolution.scala:241-260, is a recursion on the
// embedded type). The two sets are built together over one walk. seen holds
// the structs on the current chain: a struct met again stops it, since a
// recursive struct is the core's report.
func tyTwice(c *feCheck, t *feType, seen map[*feType]bool) (fields, methods *tySet) {
	// pastPromotions first (MemberResolution.scala:248-252): the sets of the
	// embedded members, each promoted by one, unioned among THEMSELVES; then
	// the struct's own members are unioned with that (structMemberSet, :66).
	// The order matters: a duplicate among the promoted members is fixed
	// before the struct's own member of that name wins the lookup, and union
	// carries it (duplicates ++ other.duplicates). So E{v; A; B} with A{v} and
	// B{v} keeps v as a duplicate (review T10), while in S{A; B}, A{C; x}, B{D},
	// C{x}, D{x} the x of C is hidden by A's x inside A's set before it is
	// promoted, and only D's x reaches S (review T40).
	promotedF, promotedM := tyNewSet(), tyNewSet()
	u := tyStep(t)
	if u != nil && !seen[u] {
		seen[u] = true
		defer delete(seen, u)
		for _, f := range u.Fields {
			if !f.Embedded {
				continue
			}
			pf, pm := tyTwice(c, f.Type, seen)
			promotedF.union(pf, 1)
			promotedM.union(pm, 1)
		}
	}
	fields, methods = tyNewSet(), tyNewSet()
	if u != nil {
		var names, promoted []string
		for _, f := range u.Fields {
			names = append(names, f.Name)
		}
		fields.init(names)
		// The methods an embedded type brings are those of its named type
		// (addressableMethodSet, MemberResolution.scala:272-291).
		for _, f := range u.Fields {
			if !f.Embedded {
				continue
			}
			inner := feSingle(f.Type)
			if inner != nil && feIsPointer(inner) {
				inner = feSingle(inner.Elem)
			}
			if inner != nil && inner.Kind == "named" && c.methods[inner.Decl] != nil {
				for name := range c.methods[inner.Decl] {
					promoted = append(promoted, name)
				}
			}
		}
		methods.init(promoted)
	}
	fields.union(promotedF, 0)
	methods.union(promotedM, 0)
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
}

// tyMapKey is the part of TypeTyping.scala:57-60 that reads the key's type:
//
//	error(n, s"map key $key is not comparable", !comparableType(typeSymbType(key))) ++
//	error(n, s"map key $key can neither be a ghost struct nor contain ghost fields", isStructTypeWithGhostFields(..))
//
// both at the map type.
func tyMapKey(c *feCheck, x *ast.MapType, t *feType) {
	u := feUnder(feSingle(t))
	if u == nil || feBad(u) || u.Kind != "gomap" || feBad(u.Key) {
		return // the key has a reported error, or the map was not typed
	}
	if !feComparableType(u.Key) {
		c.report(x.Pos(), "map key %s is not comparable", x.Key)
		return
	}
	if tyGhostFields(u.Key) {
		c.report(x.Pos(), "map key %s can neither be a ghost struct nor contain ghost fields", x.Key)
	}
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
	switch c.kindOf(base) {
	case "adt", "domain", "interface", "chan", "pred", "import", "gpointer":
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
		for _, f := range u.Fields {
			if f.Name == name {
				return f, true // depth 0 shadows everything
			}
		}
	}
	chains := tyChains(t, tyHasField(name))
	if len(chains) == 0 {
		return feFieldType{}, false
	}
	u := tyStep(chains[0][len(chains[0])-1].Type)
	for _, f := range u.Fields {
		if f.Name == name {
			return f, true
		}
	}
	return feFieldType{}, false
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
// refused for it. Two chains of the shallowest depth give no member, as union
// makes a duplicate of one rank (AdvancedMemberSet.scala:26-40), which the
// struct then reports (tyMemberTwice reads methods too); a deeper chain is
// shadowed by a shallower one. nil if there is none.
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
		return c.methods[inner.Decl][name]
	}
	chains := tyChains(t, func(e feFieldType) bool { return method(e) != nil })
	if len(chains) != 1 {
		return nil, nil // none, or two of the shallowest depth
	}
	m := method(chains[0][len(chains[0])-1])
	path := make([]string, len(chains[0]))
	for i, e := range chains[0] {
		path[i] = e.Name
	}
	return m, path
}
