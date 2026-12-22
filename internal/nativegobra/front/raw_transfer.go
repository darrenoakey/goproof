package front

import (
	"go/ast"
	"go/token"
)

// This rule does not unroll a loop. With no writes and a single unlabeled
// transfer, every iteration sees the same Boolean guard. A taken break and
// a false guard reach the unchanged continuation; a taken continue cannot.
// Any form that could invalidate this argument is rejected before lowering.
func rawStatelessTransfer(x *ast.ForStmt) token.Token {
	if x.Cond == nil || x.Init != nil || x.Post != nil || len(x.Body.List) != 1 {
		return token.ILLEGAL
	}
	b, ok := x.Body.List[0].(*ast.BranchStmt)
	if !ok || b.Label != nil || (b.Tok != token.BREAK && b.Tok != token.CONTINUE) {
		return token.ILLEGAL
	}
	return b.Tok
}

func (l *lowerer) statelessTransferLoop(x *ast.ForStmt, s state) ([]state, error) {
	kind := rawStatelessTransfer(x)
	if kind == token.ILLEGAL {
		return nil, unsupported(l.position(x.For), "unsupported raw Boolean loop transfer")
	}
	cond, err := l.evaluation(s).expr(x.Cond, s.path)
	if err != nil {
		return nil, err
	}
	if cond.Width != 0 {
		return nil, unsupported(l.position(x.Cond.Pos()), "stable loop requires a Boolean guard")
	}
	if kind == token.CONTINUE {
		// Keep the syntactic continuation for full lowering and its real VCs;
		// only the infeasible execution path is excluded from verification.
		s.path = and(s.path, not(cond))
	}
	return []state{s}, nil
}
