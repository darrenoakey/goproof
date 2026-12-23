package front

import (
	"fmt"
	"go/ast"
	"strings"
)

// feTyping is what one lane adds to the checker. A key names a construct, and
// the kind of its first operand after reducing named types if the rule depends
// on it. feExprKeys, feTypeKey and feStmtKey say which keys a node has. A
// handler runs only when every child of the node has a type. It returns the
// type of the node, or feInvalid after a report.
type feTyping struct {
	Types map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType
	Exprs map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType
	Stmts map[string]func(c *feCheck, sc *feScope, st ast.Stmt)

	Members map[string]bool // the feMember.Op that the lane types
	// Steps for the whole file. Names runs with the other names in collect,
	// and Late after it; Resolve when all types and methods are known; Bodies after the
	// functions; Last after ghost separation, also if there are errors.
	Names   func(c *feCheck, add func(*ast.Ident, *feEntity))
	Late    func(c *feCheck, add func(*ast.Ident, *feEntity)) // see collectLate
	Resolve func(c *feCheck)
	Bodies  func(c *feCheck)
	Last    func(c *feCheck)
	// Select and Literal give nil if the node is not theirs. base is nil if x.X is
	// a type.
	Select  func(c *feCheck, sc *feScope, x *ast.SelectorExpr, base *feType) *feType
	Literal func(c *feCheck, sc *feScope, x *ast.CompositeLit) *feType
	// Member finds a method that a type has from an embedded field, with the names
	// of the fields that lead to it. It is asked if a named type, given without a
	// pointer, declares no method of that name itself. nil if there is none.
	Member func(c *feCheck, t *feType, name string) (method *feEntity, path []string)
}

// feHooks are the lanes in the order in which they registered.
var feHooks []feTyping

// feEach calls visit for each lane.
func feEach(visit func(t *feTyping)) {
	for i := range feHooks {
		visit(&feHooks[i])
	}
}

// feScope is where a node is.
type feScope struct {
	fn *ast.FuncDecl // nil outside functions
}

var (
	feLanes = map[string]string{} // the lane of each key
	feTypes = map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType{}
	feExprs = map[string]func(c *feCheck, sc *feScope, e ast.Expr) *feType{}
	feStmts = map[string]func(c *feCheck, sc *feScope, st ast.Stmt){}
	feStems = map[string]bool{} // keys with and without the operand kind
)

// feAddTyping registers the handlers of a lane. Call it from init. A key that is
// taken panics: two meanings for one construct are a mistake in the program.
func feAddTyping(lane string, t feTyping) {
	add := func(space, key string) {
		if had, ok := feLanes[space+" "+key]; ok {
			panic(fmt.Sprintf("native front: %s %q is registered by %s and by %s", space, key, had, lane))
		}
		feLanes[space+" "+key] = lane
		parts := strings.Split(key, ":")
		for i := 2; i <= len(parts); i++ {
			feStems[strings.Join(parts[:i], ":")] = true
		}
		// index:seq and slice:seq have the kind right after the construct.
		feStems[parts[0]] = true
	}
	feHooks = append(feHooks, t)
	for k, f := range t.Types {
		add("type", k)
		feTypes[k] = f
	}
	for k, f := range t.Exprs {
		add("expr", k)
		feExprs[k] = f
	}
	for k, f := range t.Stmts {
		add("stmt", k)
		feStmts[k] = f
	}
}

// feExprStem is the key of an expression without the kind of its operand, which
// is not known before the operand has been checked.
func feExprStem(e ast.Expr) string {
	switch x := e.(type) {
	case *ast.Ident:
		return "name"
	case *ast.BasicLit:
		return "literal"
	case *ast.BinaryExpr:
		return "bin:" + x.Op.String()
	case *ast.UnaryExpr:
		return "un:" + x.Op.String()
	case *ast.StarExpr:
		return "un:*"
	case *ast.SelectorExpr:
		return "sel"
	case *ast.IndexExpr:
		return "index"
	case *ast.SliceExpr:
		return "slice"
	case *ast.TypeAssertExpr:
		return "assert type"
	case *ast.CallExpr:
		if id, ok := feUnparen(x.Fun).(*ast.Ident); ok {
			switch id.Name {
			case "len", "cap", "new", "make", "close":
				return "call:" + id.Name
			}
		}
		return "call"
	case *ast.CompositeLit:
		return "lit"
	case *feForm:
		if _, ok := feBinaries[x.Op]; ok && len(x.Args) == 2 {
			return "bin:" + x.Op
		}
		if label, _ := x.Extra.(*ast.Ident); x.Op == "old" && label != nil {
			return "form:old[]"
		}
		return "form:" + x.Op
	}
	return ""
}

// feTypeKey is the key of a type that is not a name.
func feTypeKey(e ast.Expr) string {
	switch x := e.(type) {
	case *ast.Ident, *ast.SelectorExpr:
		return "type:name"
	case *ast.StarExpr:
		return "type:pointer"
	case *ast.ArrayType:
		if x.Len == nil {
			return "type:slice"
		}
		return "type:array"
	case *ast.MapType:
		return "type:map"
	case *ast.ChanType:
		return "type:chan"
	case *ast.FuncType:
		return "type:func"
	case *ast.StructType:
		return "type:struct"
	case *ast.InterfaceType:
		return "type:interface"
	case *ast.Ellipsis:
		return "type:variadic"
	case *feForm:
		return "type:" + x.Op
	}
	return ""
}

// feStmtKey is the key of a statement.
func feStmtKey(s ast.Stmt) string {
	switch x := s.(type) {
	case *feStmt:
		return "stmt:" + x.Op
	case *ast.BlockStmt:
		return "stmt:block"
	case *ast.EmptyStmt:
		return "stmt:empty"
	case *ast.DeclStmt:
		return "stmt:declaration"
	case *ast.ExprStmt:
		return "stmt:expression"
	case *ast.AssignStmt:
		return "stmt:" + x.Tok.String()
	case *ast.IncDecStmt:
		return "stmt:" + x.Tok.String()
	case *ast.IfStmt:
		return "stmt:if"
	case *ast.ForStmt:
		return "stmt:for"
	case *ast.RangeStmt:
		return "stmt:range"
	case *ast.ReturnStmt:
		return "stmt:return"
	case *ast.BranchStmt:
		return "stmt:" + x.Tok.String()
	case *ast.LabeledStmt:
		return "stmt:label"
	case *ast.SendStmt:
		return "stmt:send"
	case *ast.GoStmt:
		return "stmt:go"
	case *ast.DeferStmt:
		return "stmt:defer"
	case *ast.SwitchStmt:
		return "stmt:switch"
	case *ast.TypeSwitchStmt:
		return "stmt:type switch"
	case *ast.SelectStmt:
		return "stmt:select"
	}
	return ""
}
