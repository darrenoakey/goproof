package smt

import "github.com/darrenoakey/goproof/solver/logic"

// treated reports whether some procedure or lemma treats the operation.
func treated(t *logic.Term) bool { return t.Op() < logic.OpSeqLit && t.Op() != logic.OpForall }

// observes reports whether the term's value is a table entry of the model, so
// that equal arguments must give equal results.
func observes(t *logic.Term) bool { return t.Op() == logic.OpApp }

// value is the candidate's value for a registered term.
func (e *engine) value(t *logic.Term) (logic.Value, error) {
	switch s := t.Sort(); s.Kind() {
	case logic.KindBool:
		return logic.BoolValue(e.truth(t)), nil
	case logic.KindInt, logic.KindRat:
		return logic.NumberValue(s, e.number(t))
	case logic.KindOpaque:
		return logic.OpaqueValue(s, e.cc.root[e.node[t]]), nil
	default:
		return logic.Value{}, &stop{CauseUnsupported, "no model yet for sort " + s.String()}
	}
}

// model reads off an interpretation of every constant and function.
func (e *engine) model() (*logic.Model, error) {
	m := logic.NewModel()
	m.Elements = e.lim.Elements
	for _, t := range e.terms {
		if t.Op() != logic.OpConst && t.Op() != logic.OpApp {
			continue
		}
		v, err := e.value(t)
		if err != nil {
			return nil, err
		}
		if t.Op() == logic.OpConst {
			m.Consts[t.Name()] = v
			continue
		}
		args := make([]logic.Value, len(t.Args()))
		for i, a := range t.Args() {
			if args[i], err = e.value(a); err != nil {
				return nil, err
			}
		}
		if m.Funcs[t.Name()] == nil {
			m.Funcs[t.Name()] = make(map[string]logic.Value)
		}
		m.Funcs[t.Name()][logic.ArgKey(args...)] = v
	}
	return m, nil
}
