// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2022 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ClientCoordinator.scala

package server

import (
	"fmt"
	"strings"
	"sync"
	"sync/atomic"

	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/server/core"
)

// The scala.concurrent.Future combinators used by the LSP frontend, over the
// existing JobFuture and UnitFuture boundaries. Continuations run on `ec`.

func lspFutureComplete[T any](p *core.Promise[T], value T, err error) {
	p.TryComplete(value, err)
}

func lspFutureSuccessful[T any](value T) JobFuture[T] {
	p := core.NewPromise[T]()
	lspFutureComplete(p, value, nil)
	return p
}

func lspFutureFailed[T any](err error) JobFuture[T] {
	p := core.NewPromise[T]()
	var zero T
	lspFutureComplete(p, zero, err)
	return p
}

// lspNonLocalReturnControl is scala.runtime.NonLocalReturnControl, thrown by a `return` inside a function literal.
type lspNonLocalReturnControl struct{ rt.Throwable }

func newLspNonLocalReturnControl() *lspNonLocalReturnControl {
	return &lspNonLocalReturnControl{rt.Throwable{Name: "scala.runtime.NonLocalReturnControl"}} // NoStackTrace
}

// lspFutureMap is Future.map: a failure is passed on, an exception thrown by f fails the result.
func lspFutureMap[A, B any](future JobFuture[A], f func(A) B, ec VerificationExecutionContext) JobFuture[B] {
	p := core.NewPromise[B]()
	go func() {
		<-future.Done()
		ec.Execute(func() {
			a, err := future.Value()
			if err != nil {
				var zero B
				lspFutureComplete(p, zero, err)
				return
			}
			b, err := rt.Try(func() B { return f(a) })
			if control, ok := err.(*lspNonLocalReturnControl); ok {
				// Future.map does not catch fatal exceptions (Promise.Transformation.handleFailure in Scala 2.13.18), and
				// NonFatal excludes every ControlThrowable: the executor reports it and p never completes.
				panic(control)
			}
			lspFutureComplete(p, b, err)
		})
	}()
	return p
}

// lspFutureRecover is Future.recover with a total handler.
func lspFutureRecover[A any](future JobFuture[A], f func(error) A, ec VerificationExecutionContext) JobFuture[A] {
	p := core.NewPromise[A]()
	go func() {
		<-future.Done()
		ec.Execute(func() {
			a, err := future.Value()
			if err != nil {
				a, err = rt.Try(func() A { return f(err) })
			}
			lspFutureComplete(p, a, err)
		})
	}()
	return p
}

// lspFutureSequence is Future.sequence: results are awaited in order and the first failure wins.
func lspFutureSequence[A any](futures []JobFuture[A]) JobFuture[[]A] {
	p := core.NewPromise[[]A]()
	go func() {
		values := []A{}
		for _, future := range futures {
			value, err := future.Value()
			if err != nil {
				lspFutureComplete(p, nil, err)
				return
			}
			values = append(values, value)
		}
		lspFutureComplete(p, values, nil)
	}()
	return p
}

// lspFutureFirstCompletedOf is Future.firstCompletedOf.
func lspFutureFirstCompletedOf[A any](futures []JobFuture[A]) JobFuture[A] {
	p := core.NewPromise[A]()
	for _, future := range futures {
		go func() {
			value, err := future.Value()
			lspFutureComplete(p, value, err)
		}()
	}
	return p
}

// lspUnitValues views a UnitFuture as a Future[Unit] with a value.
type lspUnitValues struct{ future UnitFuture }

func (u lspUnitValues) Done() <-chan struct{} { return u.future.Done() }
func (u lspUnitValues) Value() (struct{}, error) {
	<-u.future.Done()
	if failure := u.future.Failure(); failure != nil {
		return struct{}{}, rt.AsError(failure)
	}
	return struct{}{}, nil
}

// lspUnitResult views a Future[Unit] with a value as a UnitFuture.
type lspUnitResult struct{ future JobFuture[struct{}] }

func (u lspUnitResult) Done() <-chan struct{} { return u.future.Done() }
func (u lspUnitResult) Failure() any {
	if _, err := u.future.Value(); err != nil {
		return err
	}
	return nil
}

// ClientCoordinator manages per-client state and interacts with the server instance (which is shared among all clients).
// It owns one `FileManager` per open file, the two main components of a file
// manager are: `ProjectManager` and `VerificationManager`. Each `FileManager`
// also contains a `LeafManager` which holds and manages all lsp state for the
// given file. For a directory with `a.vpr`, `b.vpr`, `c.vpr` and `d.vpr`,
// where `a.vpr` imports `b.vpr` and `c.vpr` while `d.vpr` imports `c.vpr` and
// with an IDE that has all of these files open, the structure is as follows:
//
// 1x `ClientCoordinator` owns:
// - 4x `FileManager`
//
// The `FileManager` for `a.vpr` owns:
// - 1x `LeafManager` for `a.vpr`
// - 2x `LeafManager` (clones) for `b.vpr` and `c.vpr`
//
// The `FileManager` for `b.vpr` owns:
// - 1x `LeafManager` for `b.vpr` (disabled)
//
// The `FileManager` for `c.vpr` owns:
// - 1x `LeafManager` for `c.vpr` (disabled)
//
// The `FileManager` for `d.vpr` owns:
// - 1x `LeafManager` for `d.vpr`
// - 1x `LeafManager` (clone) for `c.vpr`
//
// In this structure there are two "projects" (`a.vpr` and `d.vpr`) and two
// leaves (`b.vpr` and `c.vpr`) that have their local `LeafManager` disabled.
//
// If the IDE closes `a.vpr`, the `FileManager` and all 3 `LeafManager`s it
// owns are dropped (any verification state/diagnostics are removed). The
// `LeafManager` of `b.vpr` becomes "enabled" and ready to be used, while the
// `FileManager` for `c.vpr` remains disabled due to also being a leaf of
// `d.vpr`. We duplicate the `LeafManager`s for imported files in each project
// as the lsp state might differ for the same file (e.g. if `a.vpr` and `d.vpr`
// both define a different `foo` function which `c.vpr` uses -> different go to
// definition).
type ClientCoordinator struct {
	server      *ViperServerService
	executor    VerificationExecutionContext
	localLogger *logging.Logger
	logger      *logging.Logger
	// The vars are read and written from several threads without a lock upstream, where
	// reference assignment is atomic. A nil pointer is the initial None.
	client         atomic.Pointer[rt.Option[IdeLanguageClient]]
	files          *rt.SyncMap[string, *FileManager] // each file is managed individually.
	filesCompute   sync.Mutex                        // makes computeIfAbsent atomic, as in ConcurrentHashMap
	vprFileEndings atomic.Pointer[rt.Option[[]string]]
	previousFile   atomic.Pointer[rt.Option[string]]
}

func NewClientCoordinator(server *ViperServerService, executor VerificationExecutionContext) *ClientCoordinator {
	c := &ClientCoordinator{server: server, executor: executor}
	c.localLogger = ClientLoggerObj.Apply(c, "Client logger", server.Config().LogLevel().Apply()).Get()
	c.logger = server.CombineLoggers(rt.Some(c.localLogger))
	c.files = rt.NewSyncMap[string, *FileManager]()
	return c
}

func (c *ClientCoordinator) Server() *ViperServerService  { return c.server }
func (c *ClientCoordinator) LocalLogger() *logging.Logger { return c.localLogger }
func (c *ClientCoordinator) Logger() *logging.Logger      { return c.logger }

func (c *ClientCoordinator) client_() rt.Option[IdeLanguageClient] {
	if o := c.client.Load(); o != nil {
		return *o
	}
	return rt.None[IdeLanguageClient]()
}
func (c *ClientCoordinator) setClient_(v rt.Option[IdeLanguageClient]) { c.client.Store(&v) }

func (c *ClientCoordinator) files_() *rt.SyncMap[string, *FileManager] { return c.files }

func (c *ClientCoordinator) getFile(uri string) rt.Option[*FileManager] { return c.files_().Get(uri) }

func (c *ClientCoordinator) vprFileEndings_() rt.Option[[]string] {
	if o := c.vprFileEndings.Load(); o != nil {
		return *o
	}
	return rt.None[[]string]()
}
func (c *ClientCoordinator) setVprFileEndings_(v rt.Option[[]string]) { c.vprFileEndings.Store(&v) }

func (c *ClientCoordinator) previousFile_() rt.Option[string] {
	if o := c.previousFile.Load(); o != nil {
		return *o
	}
	return rt.None[string]()
}
func (c *ClientCoordinator) setPreviousFile_(v rt.Option[string]) { c.previousFile.Store(&v) }

func (c *ClientCoordinator) Client() rt.Option[IdeLanguageClient] {
	return c.client_()
}

func (c *ClientCoordinator) SetClient(client IdeLanguageClient) {
	rt.Assert(c.client_().IsEmpty(), func() string { return "setting client failed - client has already been set" })
	c.setClient_(rt.Some(client))
}

// Exit is called when client disconnects; the server should however remain running
func (c *ClientCoordinator) Exit() {
	c.setClient_(rt.None[IdeLanguageClient]())
	c.files_().Clear()
}

func (c *ClientCoordinator) CloseFile(uri string) {
	toRemove := false
	if fm, ok := c.getFile(uri).Unpack(); ok {
		fm.SetIsOpen(false)
		fm.RemoveDiagnostics()
		toRemove = fm.IsRoot()
	}
	if toRemove {
		c.logger.Trace(fmt.Sprintf("Removing FileManager for %s", uri))
		c.files_().Remove(uri).Get().Close()
	}
}

func (c *ClientCoordinator) ResetDiagnosticsOne(uri string) {
	c.getFileManager(uri, rt.None[string]()).RemoveDiagnostics()
}

func (c *ClientCoordinator) ResetDiagnostics(uri rt.Option[string]) {
	if uri, ok := uri.Unpack(); ok {
		c.ResetDiagnosticsOne(uri)
	} else {
		for _, fm := range c.files_().ToMap().Values() {
			fm.RemoveDiagnostics()
		}
	}
}

func (c *ClientCoordinator) HandleChange(uri string, range_ *LSPRange, text string) {
	fm := c.getFileManager(uri, rt.None[string]())
	fm.Synchronized(func() {
		fm.HandleContentChange(range_, text)
	})
}

// CanVerificationBeStarted checks if verification can be started for a given file.
//
// Informs client differently depending on whether or not verification attempt was triggered manually
func (c *ClientCoordinator) CanVerificationBeStarted(uri string, content string, manuallyTriggered bool) bool {
	c.logger.Trace("canVerificationBeStarted")
	if c.server.IsRunning() {
		c.logger.Trace("server is running")
		// This should only be necessary if one wants to verify a closed file for some reason
		fm := c.getFileManager(uri, rt.Some(content))
		// This will be the new project root
		c.MakeRoot(fm)
		return true
	} else {
		c.logger.Trace("server is not running")
		if manuallyTriggered {
			c.Hint("The server is not ready yet", false, false)
		}
		c.logger.Debug("The server is not ready yet")
		return false
	}
}

func (c *ClientCoordinator) StopRunningVerification(uri string) JobFuture[bool] {
	return c.getFileManager(uri, rt.None[string]()).StopRunningVerification()
}

// StopAllRunningVerifications stops all running verifications.
//
// Returns a CF that is successfully completed if all running verifications were stopped
// successfully. Otherwise, a failed CF is returned
func (c *ClientCoordinator) StopAllRunningVerifications() UnitFuture {
	tasks := []JobFuture[struct{}]{}
	for _, fm := range c.files_().ToMap().Values() {
		tasks = append(tasks, lspFutureMap(lspUnitValues{fm.Stop()}, func(struct{}) struct{} {
			c.logger.Trace(fmt.Sprintf("stopVerification has completed for %s", fm.File().File_uri())) // URI.toString is the parsed string
			return struct{}{}
		}, c.executor))
	}
	return lspUnitResult{lspFutureMap(lspFutureSequence(tasks), func([]struct{}) struct{} {
		c.logger.Debug("all running verifications have been stopped")
		return struct{}{}
	}, c.executor)}
}

// StartVerification returns true if verification was started
func (c *ClientCoordinator) StartVerification(backendClassName string, customArgs string, uri string, manuallyTriggered bool) JobFuture[bool] {
	c.previousFile_().Filter(func(f string) bool { return f != uri }).Foreach(c.ResetDiagnosticsOne)
	c.setPreviousFile_(rt.Some(uri))
	fm := c.getFileManager(uri, rt.None[string]())
	return fm.StartVerification(backendClassName, customArgs, fm.Content(), manuallyTriggered)
}

// StartParseTypecheck returns true if parse/typecheck was started
func (c *ClientCoordinator) StartParseTypecheck(uri string) bool {
	fm := c.getFileManager(uri, rt.None[string]())
	project := uri
	if file, ok := c.getFile(uri).Unpack(); ok {
		project = file.ProjectRoot().GetOrElse(func() string { return uri })
	}
	c.previousFile_().Foreach(c.ResetDiagnosticsOne)
	c.setPreviousFile_(rt.Some(project))
	root := c.getFileManager(project, rt.None[string]())
	return root.RunParseTypecheck(fm.Content())
}

// FlushCache flushes verification cache, optionally only for a particular file
func (c *ClientCoordinator) FlushCache(uriOpt rt.Option[string], backendOpt rt.Option[string]) UnitFuture {
	uri, hasUri := uriOpt.Unpack()
	backend, hasBackend := backendOpt.Unpack()
	switch {
	case hasUri && hasBackend:
		success := c.server.FlushCachePartially(rt.Some(rt.T2(backend, uri)), rt.Some(c.localLogger))
		if success {
			return lspUnitResult{lspFutureSuccessful(struct{}{})}
		} else {
			return lspUnitResult{lspFutureFailed[struct{}](rt.NewException(fmt.Sprintf("Flushing the cache failed because no cache for backend %s and file %s not found", backend, uri)))}
		}

	case hasUri:
		return lspUnitResult{lspFutureFailed[struct{}](rt.NewException("Flushing the cache failed because no backend is currently selected"))}

	default:
		c.logger.Info("Flushing entire cache...")
		success := c.server.FlushCachePartially(rt.None[rt.Tuple2[string, string]](), rt.Some(c.localLogger))
		if success {
			return lspUnitResult{lspFutureSuccessful(struct{}{})}
		} else {
			return lspUnitResult{lspFutureFailed[struct{}](rt.NewException("Flushing the cache failed"))}
		}
	}
}

// SendStateChangeNotification notifies the client about a state change
//
// If state change is related to a particular file, its manager's state is also updated.
func (c *ClientCoordinator) SendStateChangeNotification(params *StateChangeParams, task rt.Option[VerificationManager]) {
	// update file manager's state:
	task.Foreach(func(vm VerificationManager) { vm.SetState(VerificationState.Apply(params.NewState())) })
	rt.TryCatch(func() struct{} {
		c.Client().Get().NotifyStateChanged(params)
		return struct{}{}
	}, func(e error) (struct{}, bool) {
		c.logger.Debug(fmt.Sprintf("Error while changing state: %s", rt.Str(e)))
		return struct{}{}, true
	}, nil)
}

func (c *ClientCoordinator) RefreshEndings() JobFuture[[]string] {
	if client, ok := c.Client().Unpack(); ok {
		return lspFutureMap(client.RequestVprFileEndings(), func(response *GetViperFileEndingsResponse) []string {
			c.setVprFileEndings_(rt.Some(response.FileEndings()))
			return response.FileEndings()
		}, c.executor)
	}
	return lspFutureSuccessful([]string{})
}

func (c *ClientCoordinator) IsViperSourceFile(uri string) JobFuture[bool] {
	var endings JobFuture[[]string]
	if available, ok := c.vprFileEndings_().Unpack(); ok {
		// if available, take it:
		endings = lspFutureSuccessful(available)
	} else {
		// if file endings are not yet available, get them from the client:
		endings = c.RefreshEndings()
	}
	// now check that `uri` ends with one of the file endings:
	return lspFutureMap(endings, func(endings []string) bool {
		return rt.Exists(endings, func(ending string) bool { return strings.HasSuffix(uri, ending) })
	}, c.executor)
}

// Hint has the upstream defaults showSettingsButton = false and showViperToolsUpdateButton = false.
func (c *ClientCoordinator) Hint(message string, showSettingsButton bool, showViperToolsUpdateButton bool) {
	c.Client().Foreach(func(client IdeLanguageClient) {
		client.NotifyHint(NewHintMessage(message, showSettingsButton, showViperToolsUpdateButton))
	})
}

// getFileManager has the upstream default content = None.
func (c *ClientCoordinator) getFileManager(uri string, content rt.Option[string]) *FileManager {
	createdNew := false
	coordinator := c
	createFMFunc := func() *FileManager {
		c.logger.Trace(fmt.Sprintf("FileManager created for %s", uri))
		createdNew = true
		return FileManagerObj.Apply(uri, coordinator, content, c.executor)
	}
	// we use `computeIfAbsent` instead of `putIfAbsent` such that a new FileManager is only created if it's absent
	fm := func() *FileManager {
		c.filesCompute.Lock()
		defer c.filesCompute.Unlock()
		return c.files_().GetOrElseUpdate(uri, createFMFunc)
	}()
	// Override the content if we are given one and the file manager was not just created
	if !createdNew {
		content.Foreach(fm.Content().Set)
	}
	return fm
}

func (c *ClientCoordinator) EnsureFmExists(uri string, content string) *FileManager {
	return c.getFileManager(uri, rt.Some(content))
}

func (c *ClientCoordinator) GetRoot(uri string) *FileManager {
	fm := c.getFileManager(uri, rt.None[string]())
	c.logger.Error(fmt.Sprintf("getRoot %s: %s", uri, rt.Str(fm.ProjectRoot())))
	if root, ok := fm.ProjectRoot().Unpack(); ok {
		return c.getFileManager(root, rt.None[string]())
	}
	return fm
}

///////////////////////
// Project management
///////////////////////

func (c *ClientCoordinator) AddToOtherProject(uri string, root string, getContents bool) rt.Option[string] {
	return c.getFileManager(uri, rt.None[string]()).AddToOtherProject(root, getContents)
}

func (c *ClientCoordinator) RemoveFromOtherProject(uri string, root string) {
	shouldClose := false
	if fm, ok := c.getFile(uri).Unpack(); ok {
		shouldClose = fm.RemoveFromOtherProject(root) && !fm.IsOpen()
	}
	if shouldClose {
		c.logger.Trace(fmt.Sprintf("Removing FileManager for %s", uri))
		c.files_().Remove(uri).Get().Close()
	}
}

func (c *ClientCoordinator) MakeRoot(fm *FileManager) {
	if !fm.IsRoot() {
		fm.SetupProject(rt.EmptySet[string]())
	}
}

func (c *ClientCoordinator) HandleChangeInLeaf(root string, leaf string, range_ *LSPRange, text string) {
	c.getFile(root).Foreach(func(fm *FileManager) { fm.HandleChangeInLeaf(leaf, range_, text) })
}
