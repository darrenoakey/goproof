// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2019 ETH Zurich.

// Source: Silver src/main/scala/viper/silver/cfg/silver/CfgGenerator.scala

package silver

import (
	"fmt"
	"sync/atomic"

	"gobra-direct/viper/rt"
)

// An object that provides the translation from an AST into the corresponding
// CFG.
//
// The generation proceeds in four phases:
//
// 1. In a first phase, the AST is transformed into a list of temporary
// statements. The control flow is modeled with additional (conditional) jump
// statements.
//
// 2. In a second phase, the list of statements is transformed into a control
// flow graph.
//
// 3. In a third phase, the loops are detected and edges entering and leaving
// the loops are marked as in and out edges.
//
// 4. In a fourth phase, the control flow graph is simplified by removing some
// degeneracies such as empty basic block with only one ingoing and outgoing
// edge.
type CfgGeneratorT struct{ _ byte }

var CfgGenerator = &CfgGeneratorT{}

// Returns a CFG corresponding to the given method.
//
// @param method The method.
// @return The corresponding CFG.
func (*CfgGeneratorT) MethodToCfg(method *Method, simplify bool, detect bool) *SilverCfg {
	// generate cfg for the body
	bodyCfg := method.Body().GetOrElse(func() *Seqn { return NewSeqn(nil, nil, NoPosition, NoInfo, NoTrafos) }).ToCfg(false, detect)

	// create precondition block and corresponding edge
	var preBlock SilverBlock = PreconditionBlockObj.Apply[Stmt, Exp](method.Pres())
	var preEdge SilverEdge = NewUnconditionalEdge(preBlock, bodyCfg.Entry(), Kind.Normal())

	// create cfg
	var cfg *SilverCfg
	if exit, ok := bodyCfg.Exit().Unpack(); ok {
		// create postcondition block and corresponding edge
		var postBlock SilverBlock = PostconditionBlockObj.Apply[Stmt, Exp](method.Posts())
		var postEdge SilverEdge = NewUnconditionalEdge(exit, postBlock, Kind.Normal())
		// create cfg with pre- and postconditions and local variables
		blocks := rt.Concat([]SilverBlock{preBlock, postBlock}, bodyCfg.Blocks())
		edges := rt.Concat([]SilverEdge{preEdge, postEdge}, bodyCfg.Edges())
		cfg = SilverCfgObj.Apply(blocks, edges, preBlock, rt.Some(postBlock))
	} else {
		// create cfg with preconditions and local variables but no postconditions
		blocks := rt.Prepend(preBlock, bodyCfg.Blocks())
		edges := rt.Prepend(preEdge, bodyCfg.Edges())
		cfg = SilverCfgObj.Apply(blocks, edges, preBlock, rt.None[SilverBlock]())
	}

	if simplify {
		return CfgSimplifier.Simplify[*SilverCfg, Stmt, Exp](cfg)
	}
	return cfg
}

// Returns a CFG corresponding to the given AST node.
//
// @param ast The AST node.
// @return The corresponding CFG.
func (*CfgGeneratorT) StatementToCfg(ast Stmt, simplify bool, detect bool) *SilverCfg {
	// compute cfg
	cfg, loops := CfgGenerator.ComputeCfg(ast, false)
	// detect loops
	detected := cfg
	if detect {
		detected = LoopDetector.Detect[*SilverCfg, Stmt, Exp](cfg, loops)
	}
	// simplify control flow
	if simplify {
		return CfgSimplifier.Simplify[*SilverCfg, Stmt, Exp](detected)
	}
	return detected
}

// @param ast The AST node
// @param cfgInformationReqInAst set to true if information from CFG will be translated back to AST later on
// @return
func (*CfgGeneratorT) ComputeCfg(ast Stmt, cfgInformationReqInAst bool) (*SilverCfg, rt.Map[SilverBlock, rt.Set[SilverBlock]]) {
	phase1 := NewPhase1(ast, cfgInformationReqInAst)
	phase2 := NewPhase2(phase1)
	cfg := CfgSimplifier.PruneUnreachable[*SilverCfg, Stmt, Exp](phase2.Cfg())
	loops := phase2.Loops()
	return cfg, loops
}

// A label that represents the target of a jump.
//
// @param name The name of the label.
type TmpLabel struct{ name string }

func NewTmpLabel(name string) *TmpLabel { return &TmpLabel{name} }

func (x *TmpLabel) Name() string           { return x.name }
func (*TmpLabel) ProductPrefix() string    { return "TmpLabel" }
func (x *TmpLabel) ProductElements() []any { return []any{x.name} }

type TmpLabelObjT struct{ id atomic.Int32 }

var TmpLabelObj = &TmpLabelObjT{}

func (x *TmpLabelObjT) Id() *atomic.Int32 { return &x.id }
func (x *TmpLabelObjT) Generate(name string) *TmpLabel {
	freshId := x.id.Add(1)
	return NewTmpLabel(fmt.Sprintf("%d_%s", freshId, name))
}

// An temporary statement that is used during the translation of an AST to a
// CFG.
type TmpStmt interface{ Is_TmpStmt() }

type WrappedStmt struct{ stmt Stmt }

func NewWrappedStmt(stmt Stmt) *WrappedStmt { return &WrappedStmt{stmt} }

func (*WrappedStmt) Is_TmpStmt()              {}
func (x *WrappedStmt) Stmt() Stmt             { return x.stmt }
func (*WrappedStmt) ProductPrefix() string    { return "WrappedStmt" }
func (x *WrappedStmt) ProductElements() []any { return []any{x.stmt} }

type JumpStmt struct{ target *TmpLabel }

func NewJumpStmt(target *TmpLabel) *JumpStmt { return &JumpStmt{target} }

func (*JumpStmt) Is_TmpStmt()              {}
func (x *JumpStmt) Target() *TmpLabel      { return x.target }
func (*JumpStmt) ProductPrefix() string    { return "JumpStmt" }
func (x *JumpStmt) ProductElements() []any { return []any{x.target} }

type ConditionalJumpStmt struct {
	cond                 Exp
	thnTarget, elsTarget *TmpLabel
}

func NewConditionalJumpStmt(cond Exp, thnTarget *TmpLabel, elsTarget *TmpLabel) *ConditionalJumpStmt {
	return &ConditionalJumpStmt{cond, thnTarget, elsTarget}
}

func (*ConditionalJumpStmt) Is_TmpStmt()            {}
func (x *ConditionalJumpStmt) Cond() Exp            { return x.cond }
func (x *ConditionalJumpStmt) ThnTarget() *TmpLabel { return x.thnTarget }
func (x *ConditionalJumpStmt) ElsTarget() *TmpLabel { return x.elsTarget }
func (*ConditionalJumpStmt) ProductPrefix() string  { return "ConditionalJumpStmt" }
func (x *ConditionalJumpStmt) ProductElements() []any {
	return []any{x.cond, x.thnTarget, x.elsTarget}
}

type LoopHeadStmt struct {
	invs   []Exp
	after  *TmpLabel
	loopId rt.Option[int]
}

func NewLoopHeadStmt(invs []Exp, after *TmpLabel, loopId rt.Option[int]) *LoopHeadStmt {
	return &LoopHeadStmt{invs, after, loopId}
}

func (*LoopHeadStmt) Is_TmpStmt()              {}
func (x *LoopHeadStmt) Invs() []Exp            { return x.invs }
func (x *LoopHeadStmt) After() *TmpLabel       { return x.after }
func (x *LoopHeadStmt) LoopId() rt.Option[int] { return x.loopId }
func (*LoopHeadStmt) ProductPrefix() string    { return "LoopHeadStmt" }
func (x *LoopHeadStmt) ProductElements() []any { return []any{x.invs, x.after, x.loopId} }

type EmptyStmt struct{ _ byte }

func NewEmptyStmt() *EmptyStmt { return &EmptyStmt{} }

func (*EmptyStmt) Is_TmpStmt()            {}
func (*EmptyStmt) ProductPrefix() string  { return "EmptyStmt" }
func (*EmptyStmt) ProductElements() []any { return nil }
func (*EmptyStmt) String() string         { return "EmptyStmt()" }

// The first phase of the generation of the CFG that transforms the AST into
// a list of temporary statements.
type Phase1 struct {
	ast           Stmt
	preserveGotos bool
	// The map used to look up the index of a label in the list of temporary
	// statements.
	labels *rt.MutMap[*TmpLabel, int]
	// The list of temporary statements.
	stmts *rt.Buffer[TmpStmt]
}

func NewPhase1(ast Stmt, preserveGotos bool) *Phase1 {
	x := &Phase1{ast: ast, preserveGotos: preserveGotos, labels: rt.NewMutMap[*TmpLabel, int](), stmts: rt.NewBuffer[TmpStmt]()}
	x.addStatement(NewEmptyStmt())
	x.run(ast)
	return x
}

func (x *Phase1) Labels() *rt.MutMap[*TmpLabel, int] { return x.labels }
func (x *Phase1) Stmts() *rt.Buffer[TmpStmt]         { return x.stmts }

func (x *Phase1) run(stmt Stmt) {
	switch s := stmt.(type) {
	case *If:
		// create labels
		thnTarget := TmpLabelObj.Generate("then")
		elsTarget := TmpLabelObj.Generate("else")
		afterTarget := TmpLabelObj.Generate("after")
		// conditional jump to then/else branch
		x.addStatement(NewConditionalJumpStmt(s.Cond(), thnTarget, elsTarget))
		// process then branch
		x.addLabel(thnTarget, true)
		x.run(s.Thn())
		x.addStatement(NewJumpStmt(afterTarget))
		// process else branch
		x.addLabel(elsTarget, true)
		x.run(s.Els())
		x.addStatement(NewJumpStmt(afterTarget))
		// set label after if statement
		x.addLabel(afterTarget, true)
	case *While:
		// check whether the loop is tagged with an id
		loopId := Info_GetUniqueInfo[*IdInfo](stmt.Info()).Map((*IdInfo).Id)
		// create labels
		headTarget := TmpLabelObj.Generate("head")
		loopTarget := TmpLabelObj.Generate("loop")
		afterTarget := TmpLabelObj.Generate("after")
		// process loop head
		x.addLabel(headTarget, false)
		x.addStatement(NewLoopHeadStmt(s.Invs(), afterTarget, loopId))
		x.addStatement(NewConditionalJumpStmt(s.Cond(), loopTarget, afterTarget))
		// process loop body
		x.addLabel(loopTarget, true)
		x.run(s.Body())
		x.addStatement(NewJumpStmt(headTarget))
		// set label after loop
		x.addLabel(afterTarget, true)
	case *Seqn:
		for _, local := range rt.CollectType[*LocalVarDecl](s.ScopedSeqnDeclarations()) {
			decl := NewLocalVarDeclStmt(local, local.Pos(), local.Info(), NoTrafos)
			x.addStatement(NewWrappedStmt(decl))
		}
		rt.Foreach(s.Ss(), x.run)
	case *Goto:
		target := NewTmpLabel(s.Target())
		if x.preserveGotos {
			x.addStatement(NewWrappedStmt(stmt))
		}
		x.addStatement(NewJumpStmt(target))
	case *Label:
		label := NewTmpLabel(s.Name())
		x.addLabel(label, true)
		x.addStatement(NewWrappedStmt(stmt))
	case *LocalVarAssign, *FieldAssign, *Inhale, *Exhale, *Fold, *Unfold, *Package, *Apply, *MethodCall,
		*NewStmt, *Assert, *LocalVarDeclStmt, *Assume, *Quasihavoc, *Quasihavocall:
		// handle regular, non-control statements
		x.addStatement(NewWrappedStmt(stmt))
	case ExtensionStmt:
		x.addStatement(NewWrappedStmt(stmt)) // TODO: Allow extensions to control how they are translated
	default:
		panic(rt.NewMatchError(stmt))
	}
}

// Adds the given label and maps it to the next index in the list of
// statements. Also, an empty statement is added to make sure that the
// label maps to a valid index, unless the corresponding flag is false.
//
// @param label        The label to add.
// @param addEmptyStmt Flag indicating whether an empty statement should be
//                     added.
func (x *Phase1) addLabel(label *TmpLabel, addEmptyStmt bool) {
	index := x.stmts.Len()
	x.labels.Put(label, index)
	if addEmptyStmt {
		x.addStatement(NewEmptyStmt())
	}
}

// Adds the given statement to the list of statements.
//
// @param stmt The statement to add.
func (x *Phase1) addStatement(stmt TmpStmt) { x.stmts.Append(stmt) }

// A temporary edge used during the construction of the control flow graph.
//
// The source and target are specified with respect to the index of the
// temporary statement in the list of statements that corresponds to the
// basic block at the source or the target, respectively, of the edge.
type TmpEdge interface {
	Is_TmpEdge()
	Source() int
	Target() int
}

type TmpUnconditionalEdge struct{ source, target int }

func NewTmpUnconditionalEdge(source int, target int) *TmpUnconditionalEdge {
	return &TmpUnconditionalEdge{source, target}
}

func (*TmpUnconditionalEdge) Is_TmpEdge()              {}
func (x *TmpUnconditionalEdge) Source() int            { return x.source }
func (x *TmpUnconditionalEdge) Target() int            { return x.target }
func (*TmpUnconditionalEdge) ProductPrefix() string    { return "TmpUnconditionalEdge" }
func (x *TmpUnconditionalEdge) ProductElements() []any { return []any{x.source, x.target} }

type TmpConditionalEdge struct {
	cond           Exp
	source, target int
}

func NewTmpConditionalEdge(cond Exp, source int, target int) *TmpConditionalEdge {
	return &TmpConditionalEdge{cond, source, target}
}

func (*TmpConditionalEdge) Is_TmpEdge()              {}
func (x *TmpConditionalEdge) Cond() Exp              { return x.cond }
func (x *TmpConditionalEdge) Source() int            { return x.source }
func (x *TmpConditionalEdge) Target() int            { return x.target }
func (*TmpConditionalEdge) ProductPrefix() string    { return "TmpConditionalEdge" }
func (x *TmpConditionalEdge) ProductElements() []any { return []any{x.cond, x.source, x.target} }

type Phase2 struct {
	phase1 *Phase1
	// A map mapping from indices of the list of statements (of the first
	// phase) that are at the top of a basic block to their corresponding basic
	// block.
	blocks *rt.MutMap[int, SilverBlock]
	// The list of edges.
	edges     *rt.Buffer[SilverEdge]
	entryLazy rt.Lazy[SilverBlock]
	exitLazy  rt.Lazy[SilverBlock]
	// The list buffer used to accumulate the statements of the current block.
	tmpStmts *rt.Buffer[Stmt]
	// The list buffer used to accumulate the temporary edges.
	tmpEdges *rt.Buffer[TmpEdge]
	// The stack used to keep track of the loops. The stack stores tuples where
	// the first entry is the basic block at the head of the loop and the
	// second entry is the index in the list of statements right after the last
	// statement that syntactically belongs to the loop. The second entry is
	// used to lazily remove the tuples from the stack.
	loopStack []rt.Tuple2[SilverBlock, int]
	// The index of the current block. The index is optional since there might
	// be no current block (e.g. after a jump).
	current rt.Option[int]
	// The map mapping the blocks to the set of loop heads of all loops the
	// block belongs to.
	loops_ *rt.MutMap[SilverBlock, rt.Set[SilverBlock]]
	cfg    rt.Lazy[*SilverCfg]
	loops  rt.Lazy[rt.Map[SilverBlock, rt.Set[SilverBlock]]]
}

func NewPhase2(phase1 *Phase1) *Phase2 {
	x := &Phase2{
		phase1:   phase1,
		blocks:   rt.NewMutMap[int, SilverBlock](),
		edges:    rt.NewBuffer[SilverEdge](),
		tmpStmts: rt.NewBuffer[Stmt](),
		tmpEdges: rt.NewBuffer[TmpEdge](),
		loops_:   rt.NewMutMap[SilverBlock, rt.Set[SilverBlock]](),
	}
	x.run()
	return x
}

// The entry block of the control flow graph. The value is computed lazily
// and therefore should not be accessed before all blocks are added.
func (x *Phase2) entry() SilverBlock {
	return x.entryLazy.Get(func() SilverBlock { return x.blocks.Apply(0) })
}

// The exit block of the control flow graph. The value is computed lazily
// and therefore should not be accessed before all blocks are added.
func (x *Phase2) exit() SilverBlock {
	return x.exitLazy.Get(func() SilverBlock {
		return x.current.FlatMap(x.blocks.Get).GetOrElse(func() SilverBlock { return StatementBlockObj.Apply[Stmt, Exp](nil) })
	})
}

// The cfg.
func (x *Phase2) Cfg() *SilverCfg {
	return x.cfg.Get(func() *SilverCfg {
		return SilverCfgObj.Apply(x.blocks.Values(), x.edges.ToSeq(), x.entry(), rt.Some(x.exit()))
	})
}

// The loop information used for constructing in and out edges.
func (x *Phase2) Loops() rt.Map[SilverBlock, rt.Set[SilverBlock]] {
	return x.loops.Get(x.loops_.ToMap)
}

func (x *Phase2) run() {
	for index, stmt := range x.phase1.stmts.ToSeq() {
		if _, wrapped := stmt.(*WrappedStmt); !wrapped && x.tmpStmts.NonEmpty() {
			x.finalizeBlock()
		}
		switch s := stmt.(type) {
		case *WrappedStmt:
			x.tmpStmts.Append(s.Stmt())
		case *JumpStmt:
			x.current.Foreach(func(currentIndex int) {
				x.addTmpEdge(NewTmpUnconditionalEdge(currentIndex, x.resolve(s.Target())))
			})
			x.current = rt.None[int]()
		case *ConditionalJumpStmt:
			x.current.Foreach(func(currentIndex int) {
				cond := s.Cond()
				neg := NewNot(cond, cond.Pos(), cond.Info(), cond.ErrT())
				x.addTmpEdge(NewTmpConditionalEdge(cond, currentIndex, x.resolve(s.ThnTarget())))
				x.addTmpEdge(NewTmpConditionalEdge(neg, currentIndex, x.resolve(s.ElsTarget())))
			})
			x.current = rt.None[int]()
		case *LoopHeadStmt:
			// TODO: ID
			x.current.Foreach(func(last int) {
				x.current = rt.Some(index)
				// create loop head
				var block SilverBlock = LoopHeadBlockObj.Apply[Stmt, Exp](s.Invs(), nil, s.LoopId())
				// push current loop id block onto stack
				x.loopStack = rt.Prepend(rt.T2(block, x.resolve(s.After())), x.loopStack)
				// add loop head
				x.addBlock(index, block)
				x.addTmpEdge(NewTmpUnconditionalEdge(last, index))
			})
		case *EmptyStmt:
			x.current.Foreach(func(last int) {
				x.addTmpEdge(NewTmpUnconditionalEdge(last, index))
			})
			x.current = rt.Some(index)
			x.addBlock(index, StatementBlockObj.Apply[Stmt, Exp](nil))
		default:
			panic(rt.NewMatchError(stmt))
		}
	}

	if x.tmpStmts.NonEmpty() {
		x.finalizeBlock()
	}
	rt.Foreach(rt.Map1(x.tmpEdges.ToSeq(), x.finalizeEdge), x.addEdge)
}

func (x *Phase2) resolve(label *TmpLabel) int {
	if n, ok := x.phase1.labels.Lookup(label); ok {
		return n
	}
	panic(rt.NewRuntimeException(fmt.Sprintf("Cannot resolve label '%s', probably because it is out of scope.", label.Name())))
}

func (x *Phase2) heads(index int) rt.Set[SilverBlock] {
	// lazily pop loops that we left
	for len(x.loopStack) != 0 && x.loopStack[0].F2 <= index {
		x.loopStack = rt.Tail(x.loopStack)
	}
	// return id of the current loop head
	return rt.SetOf(rt.Map1(x.loopStack, func(l rt.Tuple2[SilverBlock, int]) SilverBlock { return l.F1 })...)
}

func (x *Phase2) addBlock(index int, block SilverBlock) {
	// set loop information
	x.loops_.Put(block, x.heads(index))
	x.blocks.Put(index, block)
}

func (x *Phase2) addEdge(edge SilverEdge) { x.edges.Append(edge) }

func (x *Phase2) addTmpEdge(edge TmpEdge) {
	x.tmpEdges.Append(edge)
	if !x.blocks.Contains(edge.Target()) {
		x.blocks.Put(edge.Target(), StatementBlockObj.Apply[Stmt, Exp](nil))
	}
}

func (x *Phase2) finalizeBlock() {
	x.current.Foreach(func(index int) {
		stmts := x.tmpStmts.ToSeq()
		var block SilverBlock
		if l, ok := rt.HeadOption(stmts).GetOrElse(func() Stmt { return nil }).(*Label); ok && len(l.Invs()) != 0 {
			loopId := Info_GetUniqueInfo[*IdInfo](l.Info()).Map((*IdInfo).Id)
			label := NewLabel(l.Name(), nil, l.Pos(), l.Info(), NoTrafos)
			// This block may or may not be a loop head.
			// We store the invariant and loopId in an ordinary statement block; if it turns out to be a loop head,
			// the block will be transformed to a LoopHeadBlock in LoopDetector.augment.
			block = StatementBlockObj.Apply2(rt.Prepend[Stmt](label, rt.Tail(stmts)), l.Invs(), loopId)
		} else {
			block = StatementBlockObj.Apply[Stmt, Exp](stmts)
		}
		x.addBlock(index, block)
	})
	x.tmpStmts.Clear()
}

func (x *Phase2) finalizeEdge(edge TmpEdge) SilverEdge {
	source := x.blocks.Apply(edge.Source())
	target := x.blocks.Apply(edge.Target())
	switch e := edge.(type) {
	case *TmpUnconditionalEdge:
		return NewUnconditionalEdge(source, target, Kind.Unknown())
	case *TmpConditionalEdge:
		return NewConditionalEdge(e.Cond(), source, target, Kind.Unknown())
	}
	panic(rt.NewMatchError(edge))
}
