// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/core/ViperCache.scala

package server

import (
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"reflect"
	"time"
	"unicode/utf16"

	"gobra-direct/viper/deps/liftjson"
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silicon"
	"gobra-direct/viper/silver"
)

// ===== CACHE OBJECT ==================================================================

type ViperCacheT struct {
	CacheBase
	backendSpecificCache_ bool
	logger_ *logging.Logger
	cacheFile_ rt.Option[*rt.Path]
}
var ViperCache = newViperCache()
func newViperCache() *ViperCacheT {
	c := &ViperCacheT{}
	c.InitCache(c)
	c.backendSpecificCache_ = false
	return c
}
func (c *ViperCacheT) Logger_() *logging.Logger { return c.logger_ }
func (c *ViperCacheT) SetLogger_(v *logging.Logger) { c.logger_ = v }
func (c *ViperCacheT) Logger() *logging.Logger { return c.logger_ }
func (c *ViperCacheT) CacheFile_() rt.Option[*rt.Path] { return c.cacheFile_ }
func (c *ViperCacheT) SetCacheFile_(v rt.Option[*rt.Path]) { c.cacheFile_ = v }

// throwableMessage is Throwable.getMessage.
func throwableMessage(e error) string {
	if t, ok := e.(interface{ GetMessage() string }); ok {
		return t.GetMessage()
	}
	return e.Error()
}

func (c *ViperCacheT) Initialize(logger *logging.Logger, backendSpecificCache bool, cacheFile rt.Option[string]) {
	c.backendSpecificCache_ = backendSpecificCache
	c.logger_ = logger

	c.cacheFile_ = cacheFile.Map(func(file string) *rt.Path { return rt.NewPath(file) })

	if file, ok := c.cacheFile_.Unpack(); ok {
		logger.Trace(fmt.Sprintf("Trying to initializing cache with file %s", file))
		if file.Exists() && fileCanRead(file) {
			rt.TryCatch(func() struct{} {
				formats := liftjson.DefaultFormats.WithHints(ViperCacheHelper.CacheEntryHints())

				c.SetCache_(liftjson.Read[CacheMap](file.ReadString(), formats))
				logger.Trace(fmt.Sprintf("Successfully read cache from file %s", file))
				return struct{}{}
			}, func(e error) (struct{}, bool) {
				logger.Warn(fmt.Sprintf("Reading of cache file %s failed, error is: %s", file, throwableMessage(e)))
				logger.Debug(fmt.Sprintf("Error thrown: %s", rt.Str(e)))
				return struct{}{}, true
			}, nil)
		} else {
			c.logger_.Info(fmt.Sprintf("Cache file %s not found, starting with empty cache", file))
		}
	} else {
		logger.Debug("No cache file specified, starting with empty cache")
		c.ResetCache()
	}
}

// fileCanRead is java.io.File.canRead.
func fileCanRead(file *rt.Path) bool {
	f, err := os.Open(file.String())
	if err != nil {
		return false
	}
	f.Close()
	return true
}

func (c *ViperCacheT) ApplyCache(backendName string, file string, p *silver.Program) (*silver.Program, []*CacheResult) {
	file_key := c.GetKey(file, backendName)
	cacheable_ast := NewViperAst(p)
	retrieved := c.CacheBase.Retrieve(file_key, cacheable_ast)
	output_ast, cache_entries := retrieved.F1, retrieved.F2
	output_prog := output_ast.(*ViperAst).P()

	formats := liftjson.DefaultFormats.WithHints(ViperCacheHelper.ErrorNodeHints(p, file_key))

	var ver_results []*CacheResult
	for _, ce := range cache_entries {
		concerning_method := rt.Find(p.Methods(), func(method *silver.Method) bool { return method.EntityHash() == ce.ConcerningHash() }).Get()
		result := rt.TryCatch(func() *CacheResult {
			// Try to deserialize content of the cache entry
			content := liftjson.Read[*ViperCacheContent](ce.Content().(*SerializedViperCacheContent).Content(), formats, viperCacheContentClass)
			c.Logger().Trace(fmt.Sprintf("Got a cache hit for method %s and backend %s", concerning_method.Name(), backendName))
			// set cached flag:
			cachedErrors := rt.Map1(content.Errors(), c.SetCached)
			return NewCacheResult(concerning_method, rt.Up[silver.VerificationError](cachedErrors))
		}, func(e error) (*CacheResult, bool) {
			// In case parsing of the cache entry fails, abort caching & evict cache entries for this file, since hey might come from an unsupported version
			c.Logger().Warn(fmt.Sprintf("Parsing of CacheEntry for method %s and backend %s failed, error is: %s", concerning_method.Name(), backendName, throwableMessage(e)))
			c.Logger().Debug(rt.Str(e))
			c.CacheBase.ForgetFile(file_key)
			return nil, true
		}, nil)
		if result == nil {
			return p, nil
		}
		ver_results = append(ver_results, result)
	}

	return output_prog, ver_results
}

func (c *ViperCacheT) SetCached(error_ silver.AbstractVerificationError) silver.AbstractVerificationError {
	switch e := error_.(type) {
	case *silver.Internal:
		return silver.NewInternal(e.OffendingNode(), e.Reason(), true)
	case *silver.AssignmentFailed:
		return silver.NewAssignmentFailed(e.OffendingNode().(silver.AbstractAssign), e.Reason(), true)
	case *silver.CallFailed:
		return silver.NewCallFailed(e.OffendingNode().(*silver.MethodCall), e.Reason(), true)
	case *silver.ContractNotWellformed:
		return silver.NewContractNotWellformed(e.OffendingNode().(silver.Exp), e.Reason(), true)
	case *silver.PreconditionInCallFalse:
		return silver.NewPreconditionInCallFalse(e.OffendingNode().(*silver.MethodCall), e.Reason(), true)
	case *silver.PreconditionInAppFalse:
		return silver.NewPreconditionInAppFalse(e.OffendingNode().(*silver.FuncApp), e.Reason(), true)
	case *silver.ExhaleFailed:
		return silver.NewExhaleFailed(e.OffendingNode().(*silver.Exhale), e.Reason(), true)
	case *silver.InhaleFailed:
		return silver.NewInhaleFailed(e.OffendingNode().(*silver.Inhale), e.Reason(), true)
	case *silver.IfFailed:
		return silver.NewIfFailed(e.OffendingNode().(silver.Exp), e.Reason(), true)
	case *silver.WhileFailed:
		return silver.NewWhileFailed(e.OffendingNode().(silver.Exp), e.Reason(), true)
	case *silver.AssertFailed:
		return silver.NewAssertFailed(e.OffendingNode().(*silver.Assert), e.Reason(), true)
	case *silver.TerminationFailed:
		return silver.NewTerminationFailed(e.OffendingNode().(*silver.Function), e.Reason(), true)
	case *silver.PostconditionViolated:
		return silver.NewPostconditionViolated(e.OffendingNode().(silver.Exp), e.Member(), e.Reason(), true)
	case *silver.FoldFailed:
		return silver.NewFoldFailed(e.OffendingNode().(*silver.Fold), e.Reason(), true)
	case *silver.UnfoldFailed:
		return silver.NewUnfoldFailed(e.OffendingNode().(*silver.Unfold), e.Reason(), true)
	case *silver.PackageFailed:
		return silver.NewPackageFailed(e.OffendingNode().(*silver.Package), e.Reason(), true)
	case *silver.ApplyFailed:
		return silver.NewApplyFailed(e.OffendingNode().(*silver.Apply), e.Reason(), true)
	case *silver.LoopInvariantNotPreserved:
		return silver.NewLoopInvariantNotPreserved(e.OffendingNode().(silver.Exp), e.Reason(), true)
	case *silver.LoopInvariantNotEstablished:
		return silver.NewLoopInvariantNotEstablished(e.OffendingNode().(silver.Exp), e.Reason(), true)
	case *silver.FunctionNotWellformed:
		return silver.NewFunctionNotWellformed(e.OffendingNode().(*silver.Function), e.Reason(), true)
	case *silver.PredicateNotWellformed:
		return silver.NewPredicateNotWellformed(e.OffendingNode().(*silver.Predicate), e.Reason(), true)
	case *silver.MagicWandNotWellformed:
		return silver.NewMagicWandNotWellformed(e.OffendingNode().(*silver.MagicWand), e.Reason(), true)
	case *silver.LetWandFailed:
		return silver.NewLetWandFailed(e.OffendingNode().(*silver.LocalVarAssign), e.Reason(), true)
	case *silver.HeuristicsFailed:
		return silver.NewHeuristicsFailed(e.OffendingNode(), e.Reason(), true)
	case *silver.VerificationErrorWithCounterexample:
		return silver.NewVerificationErrorWithCounterexample(e.Ve(), e.Model(), e.SymState(), e.CurrentMember(), true)
	default:
		c.Logger().Warn(fmt.Sprintf("Setting a verification error to cached was not possible for %s. Make sure to handle this types of errors", rt.Str(e)))
		return e
	}
}

func (c *ViperCacheT) UpdatePosition(n silver.Node, pos silver.Position) silver.Node {
	switch t := n.(type) {
	case *silver.Trigger:
		return silver.NewTrigger(t.Exps(), pos, t.Info(), t.ErrT())
	case *silver.Program:
		return silver.NewProgram(t.Domains(), t.Fields(), t.Functions(), t.Predicates(), t.Methods(), t.Extensions(), pos, t.Info(), t.ErrT())

	// Members
	case *silver.Field:
		return silver.NewField(t.Name(), t.Typ(), pos, t.Info(), t.ErrT())
	case *silver.Function:
		return silver.NewFunction(t.Name(), rt.CastSeq[*silver.LocalVarDecl](t.FormalArgs()), t.Typ(), t.Pres(), t.Posts(), t.Body(), pos, t.Info(), t.ErrT())
	case *silver.Method:
		return silver.NewMethod(t.Name(), rt.CastSeq[*silver.LocalVarDecl](t.FormalArgs()), t.FormalReturns(), t.Pres(), t.Posts(), t.Body(), pos, t.Info(), t.ErrT())
	case *silver.Predicate:
		return silver.NewPredicate(t.Name(), rt.CastSeq[*silver.LocalVarDecl](t.FormalArgs()), t.Body(), pos, t.Info(), t.ErrT())
	case *silver.Domain:
		return silver.NewDomain(t.Name(), t.Functions(), t.Axioms(), t.TypVars(), t.Interpretations(), pos, t.Info(), t.ErrT())

	// DomainMembers
	case *silver.NamedDomainAxiom:
		return silver.NewNamedDomainAxiom(t.Name(), t.Exp(), pos, t.Info(), t.DomainName(), t.ErrT())
	case *silver.AnonymousDomainAxiom:
		return silver.NewAnonymousDomainAxiom(t.Exp(), pos, t.Info(), t.DomainName(), t.ErrT())
	case *silver.DomainFunc:
		return silver.NewDomainFunc(t.Name(), t.FormalArgs(), t.Typ(), t.Unique(), t.Interpretation(), pos, t.Info(), t.DomainName(), t.ErrT())

	// Statements
	case *silver.NewStmt:
		return silver.NewNewStmt(t.Lhs(), t.Fields(), pos, t.Info(), t.ErrT())
	case *silver.LocalVarAssign:
		return silver.NewLocalVarAssign(t.Lhs().(*silver.LocalVar), t.Rhs(), pos, t.Info(), t.ErrT())
	case *silver.FieldAssign:
		return silver.NewFieldAssign(t.Lhs().(*silver.FieldAccess), t.Rhs(), pos, t.Info(), t.ErrT())
	case *silver.Fold:
		return silver.NewFold(t.Acc(), pos, t.Info(), t.ErrT())
	case *silver.Unfold:
		return silver.NewUnfold(t.Acc(), pos, t.Info(), t.ErrT())
	case *silver.Package:
		return silver.NewPackage(t.Wand(), t.ProofScript(), pos, t.Info(), t.ErrT())
	case *silver.Apply:
		return silver.NewApply(t.Exp(), pos, t.Info(), t.ErrT())
	case *silver.Inhale:
		return silver.NewInhale(t.Exp(), pos, t.Info(), t.ErrT())
	case *silver.Exhale:
		return silver.NewExhale(t.Exp(), pos, t.Info(), t.ErrT())
	case *silver.Assert:
		return silver.NewAssert(t.Exp(), pos, t.Info(), t.ErrT())
	case *silver.MethodCall:
		return silver.NewMethodCall(t.MethodName(), t.Args(), t.Targets(), pos, t.Info(), t.ErrT())
	case *silver.Seqn:
		return silver.NewSeqn(t.Ss(), t.ScopedSeqnDeclarations(), pos, t.Info(), t.ErrT())
	case *silver.While:
		return silver.NewWhile(t.Cond(), t.Invs(), t.Body(), pos, t.Info(), t.ErrT())
	case *silver.If:
		return silver.NewIf(t.Cond(), t.Thn(), t.Els(), pos, t.Info(), t.ErrT())
	case *silver.Label:
		return silver.NewLabel(t.Name(), t.Invs(), pos, t.Info(), t.ErrT())
	case *silver.Goto:
		return silver.NewGoto(t.Target(), pos, t.Info(), t.ErrT())
	case *silver.LocalVarDeclStmt:
		return silver.NewLocalVarDeclStmt(t.Decl(), pos, t.Info(), t.ErrT())
	case *silver.LocalVarDecl:
		return silver.NewLocalVarDecl(t.Name(), t.Typ(), pos, t.Info(), t.ErrT())

	// Expressions
	case *silver.FalseLit:
		return silver.NewFalseLit(pos, t.Info(), t.ErrT())
	case *silver.NullLit:
		return silver.NewNullLit(pos, t.Info(), t.ErrT())
	case *silver.TrueLit:
		return silver.NewTrueLit(pos, t.Info(), t.ErrT())
	case *silver.IntLit:
		return silver.NewIntLit(t.I(), pos, t.Info(), t.ErrT())
	case *silver.LocalVar:
		return silver.NewLocalVar(t.Name(), t.Typ(), pos, t.Info(), t.ErrT())
	case *silver.Result:
		return silver.NewResult(t.Typ(), pos, t.Info(), t.ErrT())
	case *silver.FieldAccess:
		return silver.NewFieldAccess(t.Rcv(), t.Field(), pos, t.Info(), t.ErrT())
	case *silver.PredicateAccess:
		return silver.NewPredicateAccess(t.Args(), t.PredicateName(), pos, t.Info(), t.ErrT())
	case *silver.Unfolding:
		return silver.NewUnfolding(t.Acc(), t.Body(), pos, t.Info(), t.ErrT())
	case *silver.Applying:
		return silver.NewApplying(t.Wand(), t.Body(), pos, t.Info(), t.ErrT())
	case *silver.CondExp:
		return silver.NewCondExp(t.Cond(), t.Thn(), t.Els(), pos, t.Info(), t.ErrT())
	case *silver.Let:
		return silver.NewLet(t.Variable(), t.Exp(), t.Body(), pos, t.Info(), t.ErrT())
	case *silver.Exists:
		return silver.NewExists(t.Variables(), t.Triggers(), t.Exp(), pos, t.Info(), t.ErrT())
	case *silver.Forall:
		return silver.NewForall(t.Variables(), t.Triggers(), t.Exp(), pos, t.Info(), t.ErrT())
	case *silver.ForPerm:
		return silver.NewForPerm(t.Variables(), t.Resource(), t.Body(), pos, t.Info(), t.ErrT())
	case *silver.InhaleExhaleExp:
		return silver.NewInhaleExhaleExp(t.In(), t.Ex(), pos, t.Info(), t.ErrT())
	case *silver.WildcardPerm:
		return silver.NewWildcardPerm(pos, t.Info(), t.ErrT())
	case *silver.FullPerm:
		return silver.NewFullPerm(pos, t.Info(), t.ErrT())
	case *silver.NoPerm:
		return silver.NewNoPerm(pos, t.Info(), t.ErrT())
	case *silver.EpsilonPerm:
		return silver.NewEpsilonPerm(pos, t.Info(), t.ErrT())
	case *silver.CurrentPerm:
		return silver.NewCurrentPerm(t.Res(), pos, t.Info(), t.ErrT())
	case *silver.FieldAccessPredicate:
		return silver.NewFieldAccessPredicate(t.Loc().(*silver.FieldAccess), t.PermExp(), pos, t.Info(), t.ErrT())
	case *silver.PredicateAccessPredicate:
		return silver.NewPredicateAccessPredicate(t.Loc().(*silver.PredicateAccess), t.PermExp(), pos, t.Info(), t.ErrT())

	// Binary operators
	case *silver.Add:
		return silver.NewAdd(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.Sub:
		return silver.NewSub(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.Mul:
		return silver.NewMul(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.Div:
		return silver.NewDiv(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.Mod:
		return silver.NewMod(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.LtCmp:
		return silver.NewLtCmp(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.LeCmp:
		return silver.NewLeCmp(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.GtCmp:
		return silver.NewGtCmp(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.GeCmp:
		return silver.NewGeCmp(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.EqCmp:
		return silver.NewEqCmp(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.NeCmp:
		return silver.NewNeCmp(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.Or:
		return silver.NewOr(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.And:
		return silver.NewAnd(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.Implies:
		return silver.NewImplies(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.MagicWand:
		return silver.NewMagicWand(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.FractionalPerm:
		return silver.NewFractionalPerm(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.PermDiv:
		return silver.NewPermDiv(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.PermAdd:
		return silver.NewPermAdd(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.PermSub:
		return silver.NewPermSub(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.PermMul:
		return silver.NewPermMul(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.IntPermMul:
		return silver.NewIntPermMul(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.PermLtCmp:
		return silver.NewPermLtCmp(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.PermLeCmp:
		return silver.NewPermLeCmp(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.PermGtCmp:
		return silver.NewPermGtCmp(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.PermGeCmp:
		return silver.NewPermGeCmp(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.AnySetUnion:
		return silver.NewAnySetUnion(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.AnySetIntersection:
		return silver.NewAnySetIntersection(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.AnySetSubset:
		return silver.NewAnySetSubset(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.AnySetMinus:
		return silver.NewAnySetMinus(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.AnySetContains:
		return silver.NewAnySetContains(t.Elem(), t.S(), pos, t.Info(), t.ErrT())

	// Unary operators
	case *silver.Minus:
		return silver.NewMinus(t.Exp(), pos, t.Info(), t.ErrT())
	case *silver.Not:
		return silver.NewNot(t.Exp(), pos, t.Info(), t.ErrT())
	case *silver.PermMinus:
		return silver.NewPermMinus(t.Exp(), pos, t.Info(), t.ErrT())
	case *silver.Old:
		return silver.NewOld(t.Exp(), pos, t.Info(), t.ErrT())
	case *silver.LabelledOld:
		return silver.NewLabelledOld(t.Exp(), t.OldLabel(), pos, t.Info(), t.ErrT())
	case *silver.AnySetCardinality:
		return silver.NewAnySetCardinality(t.S(), pos, t.Info(), t.ErrT())
	case *silver.FuncApp:
		return silver.NewFuncApp(t.Funcname(), t.Args(), pos, t.Info(), t.Typ(), t.ErrT())
	case *silver.DomainFuncApp:
		return silver.NewDomainFuncApp(t.Funcname(), t.Args(), t.TypVarMap(), pos, t.Info(), t.Typ(), t.DomainName(), t.ErrT())
	case *silver.EmptySeq:
		return silver.NewEmptySeq(t.ElemTyp(), pos, t.Info(), t.ErrT())
	case *silver.ExplicitSeq:
		return silver.NewExplicitSeq(t.Elems(), pos, t.Info(), t.ErrT())
	case *silver.RangeSeq:
		return silver.NewRangeSeq(t.Low(), t.High(), pos, t.Info(), t.ErrT())
	case *silver.SeqAppend:
		return silver.NewSeqAppend(t.Left(), t.Right(), pos, t.Info(), t.ErrT())
	case *silver.SeqIndex:
		return silver.NewSeqIndex(t.S(), t.Idx(), pos, t.Info(), t.ErrT())
	case *silver.SeqTake:
		return silver.NewSeqTake(t.S(), t.N(), pos, t.Info(), t.ErrT())
	case *silver.SeqDrop:
		return silver.NewSeqDrop(t.S(), t.N(), pos, t.Info(), t.ErrT())
	case *silver.SeqContains:
		return silver.NewSeqContains(t.Elem(), t.S(), pos, t.Info(), t.ErrT())
	case *silver.SeqUpdate:
		return silver.NewSeqUpdate(t.S(), t.Idx(), t.Elem(), pos, t.Info(), t.ErrT())
	case *silver.SeqLength:
		return silver.NewSeqLength(t.S(), pos, t.Info(), t.ErrT())

	// others
	case *silver.EmptySet:
		return silver.NewEmptySet(t.ElemTyp(), pos, t.Info(), t.ErrT())
	case *silver.ExplicitSet:
		return silver.NewExplicitSet(t.Elems(), pos, t.Info(), t.ErrT())
	case *silver.EmptyMultiset:
		return silver.NewEmptyMultiset(t.ElemTyp(), pos, t.Info(), t.ErrT())
	case *silver.ExplicitMultiset:
		return silver.NewExplicitMultiset(t.Elems(), pos, t.Info(), t.ErrT())
	default:
		c.Logger().Warn(fmt.Sprintf("The location was not updated for the node %s. Make sure to handle this type of node", rt.Str(t)))
		return t
	}
}

func (c *ViperCacheT) Update2(backendName string, file string, method *silver.Method, program *silver.Program, errors []silver.AbstractVerificationError) []*CacheEntry {
	viperMethod := NewViperMethod(method)
	deps := viperMethod.GetDependencies(NewViperAst(program))
	content := c.CreateCacheContent(backendName, file, program, errors)
	file_key := c.GetKey(file, backendName)
	return c.CacheBase.Update(file_key, NewViperMethod(method), deps, content)
}

func (c *ViperCacheT) ForgetFile2(backendName string, file string) rt.Option[string] {
	key := c.GetKey(file, backendName)
	return c.CacheBase.ForgetFile(key)
}

func (c *ViperCacheT) WriteToFile() {
	c.cacheFile_.Foreach(func(file *rt.Path) {
		c.logger_.Trace(fmt.Sprintf("Writing cache to file %s", fileCanonicalPath(file)))
		formats := liftjson.DefaultFormats.WithHints(ViperCacheHelper.CacheEntryHints())
		rt.TryCatch(func() struct{} {
			file.WriteString(liftjson.Write(c.Cache_(), formats))
			return struct{}{}
		}, func(e error) (struct{}, bool) {
			c.logger_.Warn(fmt.Sprintf("Writing of cache failed with error: %s", throwableMessage(e)))
			c.logger_.Debug(rt.Str(e))
			return struct{}{}, true
		}, nil)
	})
}

// fileCanonicalPath is java.io.File.getCanonicalPath: links are resolved in the
// existing part of the path, and the remainder does not have to exist.
func fileCanonicalPath(file *rt.Path) string {
	abs, err := filepath.Abs(file.String())
	if err != nil {
		panic(rt.NewIOException(err.Error()))
	}
	rest := ""
	for prefix := abs; ; prefix = filepath.Dir(prefix) {
		if resolved, err := filepath.EvalSymlinks(prefix); err == nil {
			return filepath.Join(resolved, rest)
		}
		if prefix == filepath.Dir(prefix) {
			return abs
		}
		rest = filepath.Join(filepath.Base(prefix), rest)
	}
}

func (c *ViperCacheT) ResetCache() bool {
	ViperCacheHelper.Reset_node_hash_memo()
	return c.CacheBase.ResetCache()
}

func (c *ViperCacheT) GetKey(file string, backendName string) string {
	if c.backendSpecificCache_ {
		return backendName + file
	}
	return file
}

func (c *ViperCacheT) CreateCacheContent(backendName string, file string, p *silver.Program, errors []silver.AbstractVerificationError) *SerializedViperCacheContent {
	key := c.GetKey(file, backendName)

	formats := liftjson.DefaultFormats.WithHints(ViperCacheHelper.ErrorNodeHints(p, key))
	return NewSerializedViperCacheContent(liftjson.Write(NewViperCacheContent(errors), formats, viperCacheContentClass))
}

type ViperCacheHelperT struct {
	node_hash_memo_ rt.Map[string, rt.Map[silver.Node, string]]
	cacheEntryHints *liftjson.ShortTypeHints
}
var ViperCacheHelper = newViperCacheHelper()
func newViperCacheHelper() *ViperCacheHelperT {
	return &ViperCacheHelperT{
		node_hash_memo_: rt.EmptyMap[string, rt.Map[silver.Node, string]](),
		cacheEntryHints: newCacheEntryHints(),
	}
}
func (h *ViperCacheHelperT) Node_hash_memo() rt.Map[string, rt.Map[silver.Node, string]] { return h.node_hash_memo_ }

func (h *ViperCacheHelperT) Reset_node_hash_memo() {
	h.node_hash_memo_ = rt.EmptyMap[string, rt.Map[silver.Node, string]]()
}

// Hex is h.hashCode.toHexString.
func (*ViperCacheHelperT) Hex(h string) string { return fmt.Sprintf("%x", uint32(javaStringHashCode(h))) }

// javaStringHashCode is java.lang.String.hashCode; rt.Hash uses a different hash function for strings.
func javaStringHashCode(s string) int32 {
	var h int32
	for _, c := range utf16.Encode([]rune(s)) {
		h = 31*h + int32(c)
	}
	return h
}

// getHashForNode is used for computing unique-ish hashes of AST nodes. The hash should
// allow us to identify the same node in a later AST such that verification results
// can be reused. Structural equality on the other hand is too weak as two identical
// statements in a method would be equal / result in the same hash (e.g. see
// test/resources/viper/issues/00023.vpr). To mitigate this issue, a node's position in
// the AST is considered in addition to its children. We do so by including a node's index
// in its parent's children list in the hash calculations. This index is passed as `idx`
// argument. This avoids having the same hash for two (structurally equivalent) children
// of the same parent.
//
// It is important that the hash depends only on the part of the AST node
// that will **not** be cached. Otherwise, we do not have the guarantee
// that the mapping [[Node]]->[[String]] remains constant before and after caching.
// Currently, we only cache method bodies.
//
// This method performs an optimization: we need to get a hash for any node,
// but the hash is computed lazily only for [[Hashable]] nodes.
//
// Unfortunately, the type [[Node]] is used in the project in many places where
// [[Hashable]] would be preferable. For such nodes, we need to add additional
// memoization (normally, memoization is done via trait [[Hashable]]'s lazy val).
//
// The key parameter is used for specifying external keys as (backend, file).
// This is needed for removing separate parts of the hash table.
//
// See ForgetFile.
func (h *ViperCacheHelperT) getHashForNode(node silver.Node, idx int, key string) string {
	addIdxToHash := func(hash string) string { return fmt.Sprintf("%d%s", idx, hash) }

	// Members don't need an id, since we don't want their order to matter for caching
	if m, ok := node.(*silver.Method); ok {
		return h.RemoveBody(m).EntityHash()
	}
	if m, ok := node.(silver.Member); ok {
		return m.EntityHash()
	}
	if hn, ok := node.(silver.Hashable); ok {
		return addIdxToHash(hn.EntityHash())
	}
	for {
		memo, ok := h.node_hash_memo_.Get(key).Unpack()
		if !ok {
			h.node_hash_memo_ = h.node_hash_memo_.Updated(key, rt.EmptyMap[silver.Node, string]())
			continue // tail call with the same node and idx
		}
		if hash, ok := memo.Get(node).Unpack(); ok {
			return hash
		}
		if memo.Len() > 100 || h.node_hash_memo_.Len() > 100 {
			ViperCache.Logger().Warn("[WARNING] ViperCache has memoized more than 100 non-Hashable nodes." +
				" Consider optimizing the code.")
		}
		hash := addIdxToHash(silver.CacheHelper.ComputeEntityHash("", node))

		updatedMap := h.Node_hash_memo().Apply(key).Updated(node, hash)
		h.node_hash_memo_ = h.node_hash_memo_.Updated(key, updatedMap)
		return hash
	}
}

// posEquals checks if two (error) nodes have equal position
//
// Note: positions can be specified in various forms (line/col, identifier, etc).
func (*ViperCacheHelperT) posEquals(nodeToFind silver.Node, curr silver.Node) bool {
	//Nodes must be of equal type to have equal
	if reflect.TypeOf(nodeToFind) != reflect.TypeOf(curr) {
		return false
	}

	// If current node is of type ErrorNode, positions can be compared.
	if en, ok := curr.(silver.ErrorNode); ok {
		return rt.Equal(nodeToFind.(silver.ErrorNode).Pos(), en.Pos())
	}
	return false
}

// computeAccessPath computes a path from one Node to another.
//
// The returned strings are node hashes. The List of string therefore is the list of nodes (hashes)
// that are found on the path from the current node to the sought node.
func (h *ViperCacheHelperT) computeAccessPath(nodeToFind silver.Node, curr silver.Node, key string) rt.Option[[]string] {
	if h.posEquals(nodeToFind, curr) {
		// Both nodes are equal, return an empty Path (I.e., some empty list)
		return rt.Some([]string{})
	}
	if _, ok := nodeToFind.(*silver.Forall); ok {
		if forall, ok := curr.(*silver.Forall); ok && h.posEquals(nodeToFind, forall.AutoTrigger()) {
			// Special case for auto triggers
			return rt.Some([]string{})
		}
	}
	// If the nodes are not equal ...
	logger := ViperCache.Logger()
	subnodes := curr.Subnodes()
	logger.Trace(fmt.Sprintf("curr = %s; curr.subnodes = %s", curr.ToOneLinerStr(),
		rt.MkString(rt.Map1(subnodes, silver.Node.ToOneLinerStr), "List(", ", ", ")")))
	for idx, node := range subnodes {
		// Go through all the node's children and recursively compute the path to the sought node from there
		if access_path, ok := h.computeAccessPath(nodeToFind, node, key).Unpack(); ok {
			// If a path is returned, the right subnodes was found. Compute hash of current node
			// and append it to the path list.
			hash := h.getHashForNode(node, idx, key)
			logger.Trace(fmt.Sprintf(" (%s -> %s)", node.ToOneLinerStr(), h.Hex(hash)))
			return rt.Some(rt.Prepend(hash, access_path))
		}
	}
	return rt.None[[]string]()
}

// GetAccessPath computes a node's path through the program.
//
// Note that a program is itself a (root-) node.
func (h *ViperCacheHelperT) GetAccessPath(nodeToFind silver.Node, p *silver.Program, key string) []string {
	ViperCache.Logger().Trace(fmt.Sprintf("Computing access path for node %s...", nodeToFind.ToOneLinerStr()))
	path, ok := h.computeAccessPath(nodeToFind, p, key).Unpack()
	if !ok {
		panic(rt.NewException(fmt.Sprintf("Cache: error determining the access path, the offending node (%s) has not been found in the program.", rt.Str(nodeToFind))))
	}
	return path
}

func (h *ViperCacheHelperT) str(n silver.Node, idx int, key string) string {
	return fmt.Sprintf("(%s -> %s)", n.ToOneLinerStr(), h.Hex(h.getHashForNode(n, idx, key)))
}

// nodeClassName is node.getClass.getName. The nodes declared outside of viper.silver.ast are listed explicitly.
func nodeClassName(node silver.Node) string {
	switch any(node).(type) {
	case *silver.ExampleDeclaration,
		*silver.ExampleStmt,
		*silver.ExampleExp:
		return "viper.silver.plugin.ParserPluginTemplate$" + reflect.TypeOf(node).Elem().Name()
	case *silver.SIFLowExp,
		*silver.SIFLowEventExp,
		*silver.SIFRelExp,
		*silver.SIFReturnStmt,
		*silver.SIFBreakStmt,
		*silver.SIFContinueStmt,
		*silver.SIFRaiseStmt,
		*silver.SIFExceptionHandler,
		*silver.SIFTryCatchStmt,
		*silver.SIFDeclassifyStmt,
		*silver.SIFInlinedCallStmt,
		*silver.SIFAssertNoException,
		*silver.SIFLowExitExp,
		*silver.SIFTerminatesExp:
		return rt.JavaClassName("viper.silver.plugin.sif", node)
	case *silver.Adt,
		*silver.AdtConstructor,
		*silver.AdtType,
		*silver.AdtConstructorApp,
		*silver.AdtDestructorApp,
		*silver.AdtDiscriminatorApp:
		return rt.JavaClassName("viper.silver.plugin.standard.adt", node)
	case *silver.RdPerm:
		return rt.JavaClassName("viper.silver.plugin.standard.arp", node)
	case *silver.PredicateInstance:
		return rt.JavaClassName("viper.silver.plugin.standard.predicateinstance", node)
	case *silver.Refute:
		return rt.JavaClassName("viper.silver.plugin.standard.refute", node)
	case *silver.Unreachable:
		return rt.JavaClassName("viper.silver.plugin.standard.smoke", node)
	case *silver.DecreasesTuple,
		*silver.DecreasesWildcard,
		*silver.DecreasesStar:
		return rt.JavaClassName("viper.silver.plugin.standard.termination", node)
	case *silicon.TryBlock:
		return rt.JavaClassName("viper.silicon.extensions", node)
	case *silver.DummyNodeT:
		return "viper.silver.verifier.DummyNode$"
	default:
		return rt.JavaClassName("viper.silver.ast", node)
	}
}

// GetNode finds a node in a program by traversing the provided accessPath
func (h *ViperCacheHelperT) GetNode(file_key string, p *silver.Program, accessPath []string, oldNodeClassName string) rt.Option[silver.Node] {
	logger := ViperCache.Logger()
	logger.Trace(fmt.Sprintf("looking for last node on access path %s...", rt.MkString(rt.Map1(accessPath, h.Hex), "List(", ", ", ")")))

	// start at root and traverse path node (hash) by node (hash)
	// the second element indicates the node's index in the list of children of its parent
	curr := rt.T2[silver.Node, int](p, 0) // the root is by definition at index 0
	for _, hash := range accessPath {
		logger.Trace(fmt.Sprintf(" ... curr = %s", h.str(curr.F1, curr.F2, file_key)))
		subnodes := rt.ZipWithIndex(curr.F1.Subnodes())
		logger.Trace(fmt.Sprintf(" ... considering hash %s among subnodes %s...", h.Hex(hash),
			rt.MkString(rt.Map1(subnodes, func(s rt.Tuple2[silver.Node, int]) string { return h.str(s.F1, s.F2, file_key) }), "List(", ", ", ")")))

		// In the list of the current node's children, find the one who's hash matches the hash
		// specified by the accesspath.
		hashed_subnode, ok := rt.Find(subnodes, func(s rt.Tuple2[silver.Node, int]) bool {
			return h.getHashForNode(s.F1, s.F2, file_key) == hash
		}).Unpack()
		if !ok {
			// no subnode of curr corresponds to the hash
			return rt.None[silver.Node]()
		}
		// hash corresponds to a subnode of curr.
		curr = hashed_subnode
	}

	// If path traversal successful check that found node and old node's classes match
	if nodeClassName(curr.F1) == oldNodeClassName {
		logger.Trace(fmt.Sprintf(" ==> found node: %s", h.str(curr.F1, curr.F2, file_key)))
		return rt.Some(curr.F1)
	}
	logger.Trace(" ==> node not found!")
	return rt.None[silver.Node]()
}

func (*ViperCacheHelperT) RemoveBody(m *silver.Method) *silver.Method {
	return silver.NewMethod(m.Name(), rt.CastSeq[*silver.LocalVarDecl](m.FormalArgs()), m.FormalReturns(), m.Pres(), m.Posts(),
		rt.None[*silver.Seqn](), m.Pos(), silver.NewConsInfo(m.Info(), silver.Cached), m.ErrT())
}

// CacheEntryHints are the type hints needed to serialize & deserialize the CacheEntry class, containing a SerializedViperCacheContent
func (h *ViperCacheHelperT) CacheEntryHints() *liftjson.ShortTypeHints { return h.cacheEntryHints }

func newCacheEntryHints() *liftjson.ShortTypeHints {
	serialize := func(x any) (*liftjson.JObject, bool) {
		ce, ok := x.(*CacheEntry)
		if !ok {
			return nil, false
		}
		return liftjson.NewJObject([]*liftjson.JField{
			liftjson.NewJField("concerningHash", liftjson.NewJString(ce.ConcerningHash())),
			liftjson.NewJField("dependencyHash", liftjson.NewJString(ce.DependencyHash())),
			liftjson.NewJField("content", liftjson.NewJString(ce.Content().(*SerializedViperCacheContent).Content())),
			liftjson.NewJField("created", liftjson.NewJInt(big.NewInt(ce.Created().Unix()))),
			liftjson.NewJField("lastAccessed", liftjson.NewJInt(big.NewInt(ce.LastAccessed().Unix()))),
		}), true
	}
	// The pattern requires exactly these five fields in this order.
	deserialize := func(x rt.Tuple2[string, *liftjson.JObject]) (any, bool) {
		fields := x.F2.Obj()
		names := []string{"concerningHash", "dependencyHash", "content", "created", "lastAccessed"}
		if x.F1 != "CacheEntry" || len(fields) != len(names) {
			return nil, false
		}
		for i, name := range names {
			if fields[i].Name() != name {
				return nil, false
			}
		}
		concerningHash, ok1 := fields[0].Value().(*liftjson.JString)
		dependencyHash, ok2 := fields[1].Value().(*liftjson.JString)
		content, ok3 := fields[2].Value().(*liftjson.JString)
		createdEpochSeconds, ok4 := fields[3].Value().(*liftjson.JInt)
		lastAccessedEpochSeconds, ok5 := fields[4].Value().(*liftjson.JInt)
		if !(ok1 && ok2 && ok3 && ok4 && ok5) {
			return nil, false
		}
		return NewCacheEntry(concerningHash.S(), NewSerializedViperCacheContent(content.S()), dependencyHash.S(),
			time.Unix(createdEpochSeconds.Num().Int64(), 0).UTC(), time.Unix(lastAccessedEpochSeconds.Num().Int64(), 0).UTC()), true
	}
	return liftjson.NewShortTypeHints([]*liftjson.Class{
		liftjson.NewClass("viper.server.vsi.CacheEntry", NewCacheEntry, "concerningHash", "content", "dependencyHash", "created", "lastAccessed"),
	}, serialize, deserialize)
}

// ErrorNodeHints generates type  hints needed to serialize & deserialize AbstractVerificationErrors and replaces nodes,
// occurring inside the error with their counterparts in the new program
//
// The names in the class descriptors are the constructor parameters, which the original obtains by reflection.
func (h *ViperCacheHelperT) ErrorNodeHints(program *silver.Program, file_key string) *liftjson.ShortTypeHints {
	serialize := func(x any) (*liftjson.JObject, bool) {
		node, ok := x.(silver.Node)
		if !ok {
			return nil, false
		}
		path := rt.Map1(h.GetAccessPath(node, program, file_key), func(s string) liftjson.JValue { return liftjson.NewJString(s) })
		return liftjson.NewJObject([]*liftjson.JField{
			liftjson.NewJField("node", liftjson.NewJArray(path)),
			liftjson.NewJField("class", liftjson.NewJString(nodeClassName(node))),
		}), true
	}
	deserialize := func(x rt.Tuple2[string, *liftjson.JObject]) (any, bool) {
		fields := x.F2.Obj()
		if len(fields) != 2 || fields[0].Name() != "node" || fields[1].Name() != "class" {
			return nil, false
		}
		accessPath, ok1 := fields[0].Value().(*liftjson.JArray)
		className, ok2 := fields[1].Value().(*liftjson.JString)
		// The original also checks that className denotes a subclass of Node. Only serialize
		// above writes objects of this shape, and it does so for nodes only; for any other
		// class name GetNode finds no node, which makes the deserialization fail as well.
		if !(ok1 && ok2) {
			return nil, false
		}
		parsedAccessPath := rt.Map1(accessPath.Arr(), func(x liftjson.JValue) string {
			s, ok := x.(*liftjson.JString)
			if !ok {
				panic(liftjson.NewMappingException("Unexpected token "+rt.Str(x)+" in accessPath", nil))
			}
			return s.S()
		})
		node, ok := h.GetNode(file_key, program, parsedAccessPath, className.S()).Unpack()
		if !ok {
			// As in the original, `getOrElse(() => throw ...)` returns the function instead of throwing. lift-json then
			// rejects it as a constructor argument, so that reading fails with that exception.
			return func() any {
				panic(liftjson.NewMappingException("No matching node found while trying to deserialize errors", nil))
			}, true
		}
		return node, true
	}
	return liftjson.NewShortTypeHints([]*liftjson.Class{
		liftjson.NewClass("viper.silver.verifier.errors$Internal", silver.NewInternal, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$AssignmentFailed", silver.NewAssignmentFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$CallFailed", silver.NewCallFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$ContractNotWellformed", silver.NewContractNotWellformed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$PreconditionInCallFalse", silver.NewPreconditionInCallFalse, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$PreconditionInAppFalse", silver.NewPreconditionInAppFalse, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$ExhaleFailed", silver.NewExhaleFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$InhaleFailed", silver.NewInhaleFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$IfFailed", silver.NewIfFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$WhileFailed", silver.NewWhileFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$AssertFailed", silver.NewAssertFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$TerminationFailed", silver.NewTerminationFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$PostconditionViolated", silver.NewPostconditionViolated, "offendingNode", "member", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$FoldFailed", silver.NewFoldFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$UnfoldFailed", silver.NewUnfoldFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$PackageFailed", silver.NewPackageFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$ApplyFailed", silver.NewApplyFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$LoopInvariantNotPreserved", silver.NewLoopInvariantNotPreserved, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$LoopInvariantNotEstablished", silver.NewLoopInvariantNotEstablished, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$FunctionNotWellformed", silver.NewFunctionNotWellformed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$PredicateNotWellformed", silver.NewPredicateNotWellformed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$MagicWandNotWellformed", silver.NewMagicWandNotWellformed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$LetWandFailed", silver.NewLetWandFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$HeuristicsFailed", silver.NewHeuristicsFailed, "offendingNode", "reason", "cached"),
		liftjson.NewClass("viper.silver.verifier.errors$VerificationErrorWithCounterexample", silver.NewVerificationErrorWithCounterexample, "ve", "model", "symState", "currentMember", "cached"),
		liftjson.NewClass("viper.silver.verifier.reasons$InternalReason", silver.NewInternalReason, "offendingNode", "explanation"),
		liftjson.NewClass("viper.silver.verifier.reasons$FeatureUnsupported", silver.NewFeatureUnsupported, "offendingNode", "explanation"),
		liftjson.NewClass("viper.silver.verifier.reasons$UnexpectedNode", silver.NewUnexpectedNode, "offendingNode", "explanation", "stackTrace"),
		liftjson.NewClass("viper.silver.verifier.reasons$AssertionFalse", silver.NewAssertionFalse, "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$EpsilonAsParam", silver.NewEpsilonAsParam, "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$ReceiverNull", silver.NewReceiverNull, "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$DivisionByZero", silver.NewDivisionByZero, "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$NegativePermission", silver.NewNegativePermission, "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$InsufficientPermission", silver.NewInsufficientPermission, "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$InvalidPermMultiplication", silver.NewInvalidPermMultiplication, "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$MagicWandChunkNotFound", silver.NewMagicWandChunkNotFound, "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$QPAssertionNotInjective", silver.NewQPAssertionNotInjective, "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$LabelledStateNotReached", silver.NewLabelledStateNotReached, "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$SeqIndexNegative", silver.NewSeqIndexNegative, "seq", "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$SeqIndexExceedsLength", silver.NewSeqIndexExceedsLength, "seq", "offendingNode"),
		liftjson.NewClass("viper.silver.verifier.reasons$MapKeyNotContained", silver.NewMapKeyNotContained, "map", "offendingNode"),
	}, serialize, deserialize)
}

// ===== AUXILIARY CLASSES ==================================================================

// SerializedViperCacheContent is the serialized CacheContent implementation of ViperCacheContent. We use this helper class to
// store the cache content, since it is easier to serialize/deserialize errors when the program ast is accessible, because we
// need to update error nodes inside errors to match the new ast.
type SerializedViperCacheContent struct{ content string }
func NewSerializedViperCacheContent(content string) *SerializedViperCacheContent { return &SerializedViperCacheContent{content} }
func (*SerializedViperCacheContent) Is_CacheContent() {}
func (s *SerializedViperCacheContent) Content() string { return s.content }
func (*SerializedViperCacheContent) ProductPrefix() string { return "SerializedViperCacheContent" }
func (s *SerializedViperCacheContent) ProductElements() []any { return []any{s.content} }

// ViperCacheContent contains the verification results of a viper verification run
type ViperCacheContent struct{ errors []silver.AbstractVerificationError }
func NewViperCacheContent(errors []silver.AbstractVerificationError) *ViperCacheContent { return &ViperCacheContent{errors} }
func (c *ViperCacheContent) Errors() []silver.AbstractVerificationError { return c.errors }
func (*ViperCacheContent) ProductPrefix() string { return "ViperCacheContent" }
func (c *ViperCacheContent) ProductElements() []any { return []any{c.errors} }

// viperCacheContentClass describes ViperCacheContent, which has no type hint.
var viperCacheContentClass = liftjson.NewClass("viper.server.core.ViperCacheContent", NewViperCacheContent, "errors")

// AccessPath holds a List of Numbers
type AccessPath struct{ accessPath []any }
func NewAccessPath(accessPath []any) *AccessPath { return &AccessPath{accessPath} }
func (a *AccessPath) AccessPath() []any { return a.accessPath }
func (a *AccessPath) String() string {
	hashes := rt.Map1(a.accessPath, func(n any) string { return fmt.Sprintf("%x", uint32(rt.Hash(n))) })
	return "AccessPath(accessPath=" + rt.MkString(hashes, "List(", ", ", ")") + ")"
}

type ViperAst struct{ p *silver.Program }
func NewViperAst(p *silver.Program) *ViperAst { return &ViperAst{p} }
func (*ViperAst) Is_Ast() {}
func (a *ViperAst) P() *silver.Program { return a.p }
func (*ViperAst) ProductPrefix() string { return "ViperAst" }
func (a *ViperAst) ProductElements() []any { return []any{a.p} }
func (a *ViperAst) String() string { return "ViperAst(" + rt.Str(a.p) + ")" }

func (a *ViperAst) Compose(cs []CacheableMember) Ast {
	// FIXME Use polymorphic types instead of casts!
	p := a.p
	new_methods := rt.Map1(rt.CollectType[*ViperMethod](cs), (*ViperMethod).M)
	new_predicates := rt.Map1(rt.CollectType[*ViperPredicate](cs), (*ViperPredicate).P)
	new_functions := rt.Map1(rt.CollectType[*ViperFunction](cs), (*ViperFunction).F)
	new_program := silver.NewProgram(p.Domains(), p.Fields(),
		new_functions, new_predicates, new_methods, p.Extensions(), p.Pos(), p.Info(), p.ErrT())
	return NewViperAst(new_program)
}

func (a *ViperAst) Decompose() []CacheableMember {
	return rt.Concat(
		rt.Map1(a.p.Methods(), func(m *silver.Method) CacheableMember { return NewViperMethod(m) }),
		rt.Map1(a.p.Predicates(), func(p *silver.Predicate) CacheableMember { return NewViperPredicate(p) }),
		rt.Map1(a.p.Functions(), func(f *silver.Function) CacheableMember { return NewViperFunction(f) }))
}

func (a *ViperAst) Equals(other Ast) bool { return a.String() == other.String() }

type CacheResult struct {
	method *silver.Method
	verification_errors []silver.VerificationError
}
func NewCacheResult(method *silver.Method, verification_errors []silver.VerificationError) *CacheResult {
	return &CacheResult{method, verification_errors}
}
func (r *CacheResult) Method() *silver.Method { return r.method }
func (r *CacheResult) Verification_errors() []silver.VerificationError { return r.verification_errors }
func (*CacheResult) ProductPrefix() string { return "CacheResult" }
func (r *CacheResult) ProductElements() []any { return []any{r.method, r.verification_errors} }

type ViperMember struct{ h silver.Hashable }
func NewViperMember(h silver.Hashable) *ViperMember { return &ViperMember{h} }
func (*ViperMember) Is_Member() {}
func (m *ViperMember) H() silver.Hashable { return m.h }
func (m *ViperMember) Hash() string { return m.h.EntityHash() }
func (*ViperMember) ProductPrefix() string { return "ViperMember" }
func (m *ViperMember) ProductElements() []any { return []any{m.h} }

type ViperMethod struct{ m *silver.Method }
func NewViperMethod(m *silver.Method) *ViperMethod { return &ViperMethod{m} }
func (*ViperMethod) Is_Member() {}
func (*ViperMethod) Is_CacheableMember() {}
func (v *ViperMethod) M() *silver.Method { return v.m }
func (v *ViperMethod) Hash() string { return v.m.EntityHash() }
func (v *ViperMethod) Transform() CacheableMember {
	m := v.m
	return NewViperMethod(silver.NewMethod(m.Name(), rt.CastSeq[*silver.LocalVarDecl](m.FormalArgs()), m.FormalReturns(), m.Pres(), m.Posts(),
		rt.None[*silver.Seqn](), m.Pos(), silver.NewConsInfo(m.Info(), silver.Cached), m.ErrT()))
}
func (v *ViperMethod) GetDependencies(ast Ast) []Member {
	p := ast.(*ViperAst).P()
	return rt.Map1(p.GetDependencies(p, v.m), func(h silver.Hashable) Member { return NewViperMember(h) })
}
func (*ViperMethod) ProductPrefix() string { return "ViperMethod" }
func (v *ViperMethod) ProductElements() []any { return []any{v.m} }

// otherMembers is the common body of ViperPredicate.getDependencies and ViperFunction.getDependencies.
func otherMembers(ast Ast, hash string) []Member {
	p := ast.(*ViperAst).P()
	others := rt.Filter(p.Members(), func(m silver.Member) bool { return m.EntityHash() != hash })
	return rt.Map1(others, func(h silver.Member) Member { return NewViperMember(h) })
}

type ViperPredicate struct{ p *silver.Predicate }
func NewViperPredicate(p *silver.Predicate) *ViperPredicate { return &ViperPredicate{p} }
func (*ViperPredicate) Is_Member() {}
func (*ViperPredicate) Is_CacheableMember() {}
func (v *ViperPredicate) P() *silver.Predicate { return v.p }
func (v *ViperPredicate) Hash() string { return v.p.EntityHash() }
func (v *ViperPredicate) Transform() CacheableMember {
	p := v.p
	return NewViperPredicate(silver.NewPredicate(p.Name(), rt.CastSeq[*silver.LocalVarDecl](p.FormalArgs()), p.Body(),
		p.Pos(), silver.NewConsInfo(p.Info(), silver.Cached), p.ErrT()))
}
func (v *ViperPredicate) GetDependencies(ast Ast) []Member { return otherMembers(ast, v.Hash()) }
func (*ViperPredicate) ProductPrefix() string { return "ViperPredicate" }
func (v *ViperPredicate) ProductElements() []any { return []any{v.p} }

type ViperFunction struct{ f *silver.Function }
func NewViperFunction(f *silver.Function) *ViperFunction { return &ViperFunction{f} }
func (*ViperFunction) Is_Member() {}
func (*ViperFunction) Is_CacheableMember() {}
func (v *ViperFunction) F() *silver.Function { return v.f }
func (v *ViperFunction) Hash() string { return v.f.EntityHash() }
func (v *ViperFunction) Transform() CacheableMember {
	f := v.f
	return NewViperFunction(silver.NewFunction(f.Name(), rt.CastSeq[*silver.LocalVarDecl](f.FormalArgs()), f.Typ(), f.Pres(), f.Posts(), f.Body(),
		f.Pos(), silver.NewConsInfo(f.Info(), silver.Cached), f.ErrT()))
}
func (v *ViperFunction) GetDependencies(ast Ast) []Member { return otherMembers(ast, v.Hash()) }
func (*ViperFunction) ProductPrefix() string { return "ViperFunction" }
func (v *ViperFunction) ProductElements() []any { return []any{v.f} }
