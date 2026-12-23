package front

import (
	"go/ast"
	"go/token"

	"github.com/darrenoakey/goproof/solver/logic"
)

// Channels as values of which nothing is known, and === for type values. GO.md in
// docs/parity-lanes/abstraction has the rules. typeOf, type[T], == and isComparable
// are in raw_abs_value.go.

var absChanSort = logic.Opaque("channel")

// absChan is a channel. Its direction and its element type are in no value.
type absChan struct{ t *logic.Term }

func (v absChan) key() string                 { return "channel " + v.t.Key() }
func (v absChan) term(_ *jumpRun) *logic.Term { return v.t }
func (v absChan) fresh(r *jumpRun, name string, s jumpState) jumpState {
	return s.with(name, absAnyChan(r))
}

func absAnyChan(r *jumpRun) absChan { return absChan{r.logic().Fresh("channel", absChanSort)} }

func init() {
	// equal compares two values of one form, which value tells apart.
	equal := func(what string, negated bool, value func(v any) *logic.Term) func(*jumpRun, ast.Expr, jumpState) any {
		return func(r *jumpRun, e ast.Expr, s jumpState) any {
			var x, y ast.Expr
			switch e := e.(type) {
			case *ast.BinaryExpr:
				x, y = e.X, e.Y
			case *feForm:
				x, y = e.Args[0], e.Args[1]
			}
			a, b := value(r.value(x, s)), value(r.value(y, s))
			if a == nil || b == nil {
				r.stop(r.fail(e.Pos(), "a comparison of a %s with something else", what))
				return sliceFalse
			}
			same := termBool(r.logic().Eq(a, b))
			if negated {
				return sliceNot(same)
			}
			return same
		}
	}
	types := func(v any) *logic.Term {
		if t, ok := v.(absTypeValue); ok {
			return t.t
		}
		return nil
	}
	channels := func(v any) *logic.Term {
		if c, ok := v.(absChan); ok {
			return c.t
		}
		return nil
	}
	feAddLowering("abstraction", feLowering{
		Values: map[string]func(*jumpRun, ast.Expr, jumpState) any{
			"bin:===:type": equal("type", false, types), "bin:!==:type": equal("type", true, types),
			"bin:==:chan": equal("channel", false, channels), "bin:!=:chan": equal("channel", true, channels),
			"bin:===:chan": equal("channel", false, channels), "bin:!==:chan": equal("channel", true, channels),
		},
		Fresh: map[string]func(*jumpRun, string, *feType, jumpState) (any, jumpState){
			"chan": func(r *jumpRun, _ string, _ *feType, s jumpState) (any, jumpState) { return absAnyChan(r), s },
		},
		Zero: map[string]func(*jumpRun, *feType) any{
			"chan": func(r *jumpRun, _ *feType) any { return absChan{r.logic().Const("nil channel", absChanSort)} },
		},
		// The checker has seen that the direction may be given up.
		Convert: map[string]func(*jumpRun, any, *feType, *feType, token.Pos) any{
			"chan": func(r *jumpRun, v any, from, to *feType, at token.Pos) any {
				if _, ok := v.(absChan); !ok {
					r.stop(r.fail(at, "a value of type %s as a channel", from))
				}
				return v
			},
		},
	})
}

// absChannelInstance is a built-in predicate of a channel as an abstract predicate of
// the channel and its other arguments, or nil if the element type has no name here.
// Gobra has one for each element type, whatever the direction.
func absChannelInstance(ch *feType, name string, params int) *absPredicate {
	key, ok := absTypeKey(ch.Elem)
	if !ok {
		return nil
	}
	return &absPredicate{name: "chan " + key + "." + name, params: make([]*ast.Ident, params+1)}
}
