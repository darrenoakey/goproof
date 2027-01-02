// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/vsi/HTTP.scala

package server

import (
	"time"

	"gobra-direct/viper/deps/akkahttp"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/server/core"
)

// BasicHttp contains the bear essentials required for an HTTP server.
type BasicHttp interface {
	Is_BasicHttp()

	// Port specifies the port through which the clients may access this server instance.
	//
	// The default port number tells the system to automatically pick an available port
	// (depends on the implementation of the underlying socket library)
	Port() int
	SetPort(int)

	// Routes must be implemented to return the routes defined for this server.
	Routes() akkahttp.Route
}

// CustomizableHttp provides the functionality to add additional routes to an HTTP Server.
type CustomizableHttp interface {
	BasicHttp
	Is_CustomizableHttp()
	AddRoute(existingRoute akkahttp.Route, newRoute akkahttp.Route) akkahttp.Route
}

// CustomizableHttp_AddRoute merges two given routes into one.
func CustomizableHttp_AddRoute(_ CustomizableHttp, existingRoute akkahttp.Route, newRoute akkahttp.Route) akkahttp.Route {
	return akkahttp.Concat(existingRoute, newRoute)
}

// VerificationServerHttp extends a VerificationServer by providing common HTTP functionality.
//
// Examples for such functionality are:
//
//   - Stopping a VerifiationServer.
//   - Submitting verification requests.
//   - Requesting results for verification requests.
//
// The VerificationServer-specific functionality will need to be implemented for each individual
// server. In particular, this means providing a protocol that returns the VerificationServer's
// responses as type `akka.http.scaladsl.marshalling.ToResponseMarshallable`.
type VerificationServerHttp[AST, A any] interface {
	VerificationServer[AST, A]
	CustomizableHttp
	Is_VerificationServerHttp()

	SetRoutes() akkahttp.Route

	stoppedPromise() *core.UnitPromise
	BindingFuture() JobFuture[ServerBinding]
	SetBindingFuture(JobFuture[ServerBinding])

	// Stopped returns a future that is completed when the server is stopped.
	// Afterwards, the execution context can be terminated.
	// This function cannot be called before calling `start`.
	Stopped() UnitFuture

	// ServerStopConfirmation: implement VerificationServer- specific handling of server shutdown.
	// (Response should depend on interruption state.)
	// The two parameters are the original Try[List[String]]; err is nil on Success.
	ServerStopConfirmation(interruption_future []string, err error) akkahttp.ToResponseMarshallable

	// OnVerifyPost: implement VerificationServer- specific handling of VerificationRequests.
	OnVerifyPost(vr *Requests_VerificationRequest) akkahttp.ToResponseMarshallable

	// UnpackMessages: implement VerificationServer- specific handling of a request for streaming results.
	UnpackMessages(s Source[Envelope]) akkahttp.ToResponseMarshallable

	// VerificationRequestRejection: implement VerificationServer- specific handling of a failed request for streaming results.
	VerificationRequestRejection(jid int, e error) akkahttp.ToResponseMarshallable

	// DiscardJobConfirmation: implement VerificationServer- specific handling of a successful request for discarding a job.
	DiscardJobConfirmation(jid int, msg string) akkahttp.ToResponseMarshallable

	// DiscardJobRejection: implement VerificationServer- specific handling of a failed request for for discarding a job.
	DiscardJobRejection(jid int) akkahttp.ToResponseMarshallable
}

// VerificationServerHttpBase is the state of the BasicHttp, CustomizableHttp and
// VerificationServerHttp mixins. It is not on the main chain, so it has no SelfHolder;
// the class mixing it in delegates Start, Routes and AddRoute to the functions below.
type VerificationServerHttpBase struct {
	port int
	stoppedPromise_ *core.UnitPromise
	bindingFuture JobFuture[ServerBinding]
}
func (b *VerificationServerHttpBase) InitVerificationServerHttp() { b.stoppedPromise_ = core.NewUnitPromise() }
func (*VerificationServerHttpBase) Is_BasicHttp() {}
func (*VerificationServerHttpBase) Is_CustomizableHttp() {}
func (*VerificationServerHttpBase) Is_VerificationServerHttp() {}
func (b *VerificationServerHttpBase) Port() int { return b.port }
func (b *VerificationServerHttpBase) SetPort(v int) { b.port = v }
func (b *VerificationServerHttpBase) stoppedPromise() *core.UnitPromise { return b.stoppedPromise_ }
func (b *VerificationServerHttpBase) BindingFuture() JobFuture[ServerBinding] { return b.bindingFuture }
func (b *VerificationServerHttpBase) SetBindingFuture(v JobFuture[ServerBinding]) { b.bindingFuture = v }
func (b *VerificationServerHttpBase) Stopped() UnitFuture { return b.stoppedPromise_ }

// httpServerBinding presents Http.ServerBinding as the ServerBinding required by Terminator.
type httpServerBinding struct{ *akkahttp.ServerBinding }
func (b httpServerBinding) Unbind() UnitFuture { return b.ServerBinding.Unbind() }

// VerificationServerHttp_Start is the override of start.
//
// The returned future completes as soon as the server has been started. Before completion, `port` will be set
// to the port number selected by the HTTP server.
// The returned future does NOT indicate when the server has stopped. Use the future returned by `stopped` instead.
func VerificationServerHttp_Start[AST, A any](self VerificationServerHttp[AST, A], active_jobs int) UnitFuture {
	onExecutor := self.Executor().Execute
	self.SetAst_jobs(NewJobPool[*AstJobId, *AstHandle[rt.Option[AST]]]("AST-pool", active_jobs, self.Ast_id_fact()))
	self.SetVer_jobs(NewJobPool[*VerJobId, *VerHandle]("Verification-pool", active_jobs, self.Ver_id_fact()))
	var binding JobFuture[*akkahttp.ServerBinding] = akkahttp.Http(self.System()).NewServerAt("localhost", self.Port()).BindFlow(self.SetRoutes())
	self.SetBindingFuture(jobFutureMap(core.OnCallingThread, binding, func(serverBinding *akkahttp.ServerBinding) ServerBinding {
		return httpServerBinding{serverBinding}
	}))
	self.SetTermActor_(self.System().ActorOfNamed(
		TerminatorObj.Props(self.Ast_jobs(), self.Ver_jobs(), rt.Some(self.BindingFuture()), self.Executor()),
		TerminatorObj.GetNextTerminatorName()))
	return unitFutureFlatMap(onExecutor, binding, func(serverBinding *akkahttp.ServerBinding) UnitFuture {
		newPort := serverBinding.LocalAddress().GetPort()
		if self.Port() == 0 {
			rt.Assert(newPort != 0, func() string { return "HTTP server should have selected a non-zero port but did not" })
		} else {
			rt.Assert(self.Port() == newPort, func() string {
				return "HTTP server has selected a different port although a non-zero port has been specified"
			})
		}
		self.SetPort(newPort)
		self.SetIsRunning(true)
		return unitFutureSuccessful()
	})
}

// VerificationServerHttp_Routes is the final override of routes. As in the original,
// the arguments of path, get, post, complete and onComplete are evaluated per request.
func VerificationServerHttp_Routes[AST, A any](self VerificationServerHttp[AST, A]) akkahttp.Route {
	type handles = rt.Tuple2[rt.Option[*AstHandle[rt.Option[AST]]], *VerHandle]
	onExecutor := self.Executor().Execute
	reject := func(id int, e error) akkahttp.Route {
		return akkahttp.Complete(func() akkahttp.ToResponseMarshallable { return self.VerificationRequestRejection(id, e) })
	}
	rejectDiscard := func(id int) akkahttp.Route {
		return akkahttp.Complete(func() akkahttp.ToResponseMarshallable { return self.DiscardJobRejection(id) })
	}

	// Send GET request to "/exit".
	exit := akkahttp.Path(akkahttp.PathMatcher("exit"), func() akkahttp.Route {
		return akkahttp.Get(func() akkahttp.Route {
			// note that `stop` internally uses the `_termActor` that unbinds the server's port and terminates the execution context
			return akkahttp.OnComplete[[]string](func() akkahttp.Future[[]string] { return self.Stop() }, func(interrupted []string, err error) akkahttp.Route {
				if !self.stoppedPromise().TryComplete(err) {
					panic(rt.NewIllegalStateException("Promise already completed."))
				}
				return akkahttp.Complete(func() akkahttp.ToResponseMarshallable { return self.ServerStopConfirmation(interrupted, err) })
			})
		})
	})

	// Send POST request to "/verify".
	verify := akkahttp.Path(akkahttp.PathMatcher("verify"), func() akkahttp.Route {
		return akkahttp.Post(func() akkahttp.Route {
			return akkahttp.Entity(akkahttp.As(Requests.VerificationRequest_format().Read), func(r *Requests_VerificationRequest) akkahttp.Route {
				return akkahttp.Complete(func() akkahttp.ToResponseMarshallable { return self.OnVerifyPost(r) })
			})
		})
	})

	ast := akkahttp.Path1(akkahttp.PathMatcher("ast").Slash(akkahttp.IntNumber), func(id int) akkahttp.Route {
		ast_id := NewAstJobId(id)
		return akkahttp.Get(func() akkahttp.Route {
			handle_future, ok := self.Ast_jobs().LookupJob(ast_id).Unpack()
			if !ok {
				// TODO use AST-specific response
				return reject(id, JobNotFoundException)
			}
			return akkahttp.OnComplete[*AstHandle[rt.Option[AST]]](func() akkahttp.Future[*AstHandle[rt.Option[AST]]] { return handle_future },
				func(handle *AstHandle[rt.Option[AST]], err error) akkahttp.Route {
					if err != nil {
						// TODO use AST-specific response
						return reject(id, err)
					}
					s := SourceFromPublisher(handle.Publisher())
					return akkahttp.Complete(func() akkahttp.ToResponseMarshallable { return self.UnpackMessages(s) })
				})
		})
	})

	// Send GET request to "/verify/<jid>" where <jid> is a non-negative integer.
	// <jid> must be an ID of an existing verification job.
	verifyJob := akkahttp.Path1(akkahttp.PathMatcher("verify").Slash(akkahttp.IntNumber), func(id int) akkahttp.Route {
		ver_id := NewVerJobId(id)
		return akkahttp.Get(func() akkahttp.Route {
			handle_future, ok := self.Ver_jobs().LookupJob(ver_id).Unpack()
			if !ok {
				// Verification job with this ID is not found.
				return reject(id, JobNotFoundException)
			}
			// Combine the future AST and the future verification results.
			return akkahttp.OnComplete[handles](func() akkahttp.Future[handles] {
				return jobFutureFlatMap(onExecutor, handle_future, func(ver_handle *VerHandle) JobFuture[handles] {
					// If there exists a verification job, there should have existed
					// (or should still exist) a corresponding AST construction job.
					ast_id := ver_handle.Prev_job_id().Get()

					// The AST construction job may have been cleaned up
					// (if all of its messages were already consumed)
					ast_handle_fut, ok := self.Ast_jobs().LookupJob(ast_id).Unpack()
					if !ok {
						return jobFutureSuccessful(rt.T2(rt.None[*AstHandle[rt.Option[AST]]](), ver_handle))
					}
					return jobFutureMap(onExecutor, ast_handle_fut, func(ast_handle *AstHandle[rt.Option[AST]]) handles {
						return rt.T2(rt.Some(ast_handle), ver_handle)
					})
				})
			}, func(t handles, err error) akkahttp.Route {
				if err != nil {
					return reject(id, err)
				}
				ast_handle_maybe, ver_handle := t.F1, t.F2
				var ver_source Source[Envelope]
				if verHandleIsEmpty(ver_handle) {
					// There were no messages produced during verification.
					ver_source = SourceEmpty[Envelope]()
				} else {
					ver_source = SourceFromPublisher(ver_handle.Publisher())
				}
				var ast_source Source[Envelope]
				if ast_handle, ok := ast_handle_maybe.Unpack(); ok {
					ast_source = SourceFromPublisher(ast_handle.Publisher())
				} else {
					// The AST messages were already consumed.
					ast_source = SourceEmpty[Envelope]()
				}
				resulting_source := ver_source.Prepend(ast_source)
				return akkahttp.Complete(func() akkahttp.ToResponseMarshallable { return self.UnpackMessages(resulting_source) })
			})
		})
	})

	// Send GET request to "/discard/<jid>" where <jid> is a non-negative integer.
	// <jid> must be an ID of an existing verification job.
	discard := akkahttp.Path1(akkahttp.PathMatcher("discard").Slash(akkahttp.IntNumber), func(id int) akkahttp.Route {
		ver_id := NewVerJobId(id)
		return akkahttp.Get(func() akkahttp.Route {
			handle_future, ok := self.Ver_jobs().LookupJob(ver_id).Unpack()
			if !ok {
				return rejectDiscard(id)
			}
			return akkahttp.OnComplete[*VerHandle](func() akkahttp.Future[*VerHandle] { return handle_future }, func(handle *VerHandle, err error) akkahttp.Route {
				if err != nil {
					return rejectDiscard(id)
				}
				askTimeout := 5000 * time.Millisecond
				reply := jobFutureMapTo[*StopProcessReply](handle.Job_actor().(AskActorRef).Ask(StopVerification, askTimeout))
				interrupt_done := jobFutureMap(onExecutor, reply, (*StopProcessReply).Message)
				return akkahttp.OnSuccess[string](func() akkahttp.Future[string] { return interrupt_done }, func(msg string) akkahttp.Route {
					// note that the job's actor is stopped as soon as the job's message queue
					// completes (see `initializeProcess`)
					return akkahttp.Complete(func() akkahttp.ToResponseMarshallable { return self.DiscardJobConfirmation(id, msg) })
				})
			})
		})
	})

	return akkahttp.Concat(exit, verify, ast, verifyJob, discard)
}
