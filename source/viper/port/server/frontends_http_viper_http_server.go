// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/http/ViperHttpServer.scala

package server

import (
	"fmt"

	"gobra-direct/viper/deps/akkahttp"
	"gobra-direct/viper/deps/logging"
	"gobra-direct/viper/rt"
	"gobra-direct/viper/silver"
	"gobra-direct/viper/server/core"
)

type ViperHttpServer struct {
	ViperCoreServerBase
	VerificationServerHttpBase
}

func NewViperHttpServer(config *ViperConfig, executor VerificationExecutionContext) *ViperHttpServer {
	x := &ViperHttpServer{}
	x.InitSelf(x)
	x.InitViperCoreServer(config, executor)
	x.InitVerificationServerHttp()
	return x
}

// Start is the start(active_jobs) of VerificationServerHttp, which overrides the one of VerificationServer.
func (x *ViperHttpServer) Start(active_jobs int) UnitFuture {
	return VerificationServerHttp_Start[*silver.Program, silver.Message](x, active_jobs)
}
func (x *ViperHttpServer) Routes() akkahttp.Route {
	return VerificationServerHttp_Routes[*silver.Program, silver.Message](x)
}
func (x *ViperHttpServer) AddRoute(existingRoute akkahttp.Route, newRoute akkahttp.Route) akkahttp.Route {
	return CustomizableHttp_AddRoute(x, existingRoute, newRoute)
}

func (x *ViperHttpServer) Start2() UnitFuture {
	x.SetPort(x.Config().Port().ToOption().GetOrElse(func() int { return 0 })) // 0 causes HTTP server to automatically select a free port
	// we call here `ViperCoreServer.start()` (which internally calls `VerificationServer.start(activeJobs)`)
	// Note that `VerificationServer.start(activeJobs)` is overridden in VerificationServerHttp.
	done := core.NewUnitPromise()
	core.UnitFutureOnComplete(x.Executor().Execute, x.ViperCoreServerBase.Start2(), func(failure any) {
		if failure != nil {
			done.TryComplete(rt.AsError(failure))
			return
		}
		fmt.Printf("ViperServer online at http://localhost:%d\n", x.Port())
		done.TryComplete(nil)
	})
	return done
}

func (x *ViperHttpServer) SetRoutes() akkahttp.Route {
	return x.AddRoute(x.Routes(), x.AdditionalViperServerRoute())
}

// jsonResponse is the implicit conversion of a value to ToResponseMarshallable by its RootJsonFormat (SprayJsonSupport).
func jsonResponse[T any](format RootJsonFormat[T], value T) akkahttp.ToResponseMarshallable {
	return akkahttp.NewToResponseMarshallable(value, akkahttp.SprayJsonMarshaller(format.Write))
}

func (x *ViperHttpServer) ServerStopConfirmation(_ []string, err_msg error) akkahttp.ToResponseMarshallable {
	if err_msg == nil {
		fmt.Println("shutting down...")
		return jsonResponse(ViperIDEProtocol.ServerStopConfirmed_format(), NewServerStopConfirmed("shutting down..."))
	}
	x.GlobalLogger().Error(fmt.Sprintf("Interrupting one of the verification threads timed out: %s", rt.Str(err_msg)))
	fmt.Println("forcibly shutting down...")
	return jsonResponse(ViperIDEProtocol.ServerStopConfirmed_format(), NewServerStopConfirmed("forcibly shutting down..."))
}

func (x *ViperHttpServer) OnVerifyPost(vr *Requests_VerificationRequest) akkahttp.ToResponseMarshallable {
	arg_list := Helpers.GetArgListFromArgString(vr.Arg())
	file := rt.Last(arg_list)
	arg_list_partial := rt.DropRight(arg_list, 1)

	if !Helpers.ValidateViperFile(file) {
		return jsonResponse(ViperIDEProtocol.VerReqReject_format(), NewVerificationRequestReject("File not found"))
	}

	invalidArguments := false
	backend := rt.TryCatch(func() ViperBackendConfig {
		return ViperBackendConfigObj.Apply3(arg_list_partial)
	}, func(e error) (ViperBackendConfig, bool) {
		if _, ok := e.(*rt.IllegalArgumentException); !ok {
			return nil, false
		}
		x.GlobalLogger().Error(fmt.Sprintf("Invalid arguments: %s ", vr.Arg()) +
			"You need to specify the verification backend, e.g., `silicon [args]`")
		invalidArguments = true
		return nil, true
	}, nil)
	if invalidArguments {
		return jsonResponse(ViperIDEProtocol.VerReqReject_format(), NewVerificationRequestReject("Invalid arguments for backend."))
	}

	ast_id := x.RequestAst(file, backend, rt.None[*logging.Logger](), rt.None[silver.FileLoader]())
	ver_id := x.VerifyWithAstJob(file, ast_id, backend, rt.None[*logging.Logger]())

	return jsonResponse(ViperIDEProtocol.VerReqAccept_writer(), NewVerificationRequestAccept(ast_id, ver_id))
}

func (x *ViperHttpServer) UnpackMessages(s Source[Envelope]) akkahttp.ToResponseMarshallable {
	src_message := s.Map(func(e Envelope) silver.Message { return x.Unpack(e) })
	return akkahttp.NewToResponseMarshallable(src_message,
		akkahttp.SprayJsonSourceMarshaller[Source[silver.Message]](ViperIDEProtocol.Message_writer().Write, ViperIDEProtocol.JsonStreamingSupport()))
}

func (x *ViperHttpServer) VerificationRequestRejection(jid int, e error) akkahttp.ToResponseMarshallable {
	reject := func(msg string) akkahttp.ToResponseMarshallable {
		x.GlobalLogger().Error(msg)
		return jsonResponse(ViperIDEProtocol.VerReqReject_format(), NewVerificationRequestReject(msg))
	}
	switch e.(type) {
	case *JobNotFoundExceptionT:
		return reject(fmt.Sprintf("The verification job #%d does not exist.", jid))
	case *AstConstructionFailureExceptionT:
		return reject(fmt.Sprintf("The verification job #%d could not be created since the AST is inconsistent.", jid))
	default:
		return reject(fmt.Sprintf("The verification job #%d resulted in a terrible error: %s", jid, rt.Str(e)))
	}
}

func (x *ViperHttpServer) DiscardJobConfirmation(jid int, msg string) akkahttp.ToResponseMarshallable {
	x.GlobalLogger().Info(fmt.Sprintf("The verification job #%d was successfully stopped.", jid))
	return jsonResponse(ViperIDEProtocol.JobDiscardAccept_format(), NewJobDiscardAccept(msg))
}

func (x *ViperHttpServer) DiscardJobRejection(jid int) akkahttp.ToResponseMarshallable {
	x.GlobalLogger().Error(fmt.Sprintf("The verification job #%d does not exist.", jid))
	return jsonResponse(ViperIDEProtocol.JobDiscardReject_format(), NewJobDiscardReject(fmt.Sprintf("The verification job #%d does not exist.", jid)))
}

// completeJson is complete(value), whose argument is evaluated per request.
func completeJson[T any](format RootJsonFormat[T], value func() T) akkahttp.Route {
	return akkahttp.Complete(func() akkahttp.ToResponseMarshallable { return jsonResponse(format, value()) })
}

// AdditionalViperServerRoute nests the POST "/cache/flush" and "/alloy" routes inside path("cache" / "flush"), as in the original.
func (x *ViperHttpServer) AdditionalViperServerRoute() akkahttp.Route {
	return akkahttp.Path(akkahttp.PathMatcher("cache").Slash0(akkahttp.PathMatcher("flush")), func() akkahttp.Route {
		/**
		 * Send GET request to "/cache/flush".
		 *
		 * This will invalidate the entire cache.
		 *
		 *  Use case:
		 *  - Client decided to re-verify several files from scratch.
		 */
		flushAll := akkahttp.Get(func() akkahttp.Route {
			x.FlushCache(rt.None[*logging.Logger]())
			return completeJson(ViperIDEProtocol.CacheFlushAccept_format(), func() *CacheFlushAccept {
				return NewCacheFlushAccept("The cache has been flushed successfully.")
			})
		})
		flushFile := akkahttp.Path(akkahttp.PathMatcher("cache").Slash0(akkahttp.PathMatcher("flush")), func() akkahttp.Route {
			/**
			 * Send POST request to "/cache/flush".
			 *
			 * This will invalidate the cache for the tool and file specified.
			 *
			 *  Use case:
			 *  - Client decided to re-verify the entire file from scratch.
			 */
			return akkahttp.Post(func() akkahttp.Route {
				return akkahttp.Entity(akkahttp.As(Requests.CacheResetRequest_format().Read), func(r *Requests_CacheResetRequest) akkahttp.Route {
					if ViperCache.ForgetFile2(r.Backend(), r.File()).IsDefined() {
						x.GlobalLogger().Info(fmt.Sprintf("The cache for tool (%s) for file (%s) has been flushed successfully.", r.Backend(), r.File()))
						return completeJson(ViperIDEProtocol.CacheFlushAccept_format(), func() *CacheFlushAccept {
							return NewCacheFlushAccept(fmt.Sprintf("The cache for tool (%s) for file (%s) has been flushed successfully.", r.Backend(), r.File()))
						})
					}
					x.GlobalLogger().Error(fmt.Sprintf("The cache does not exist for tool (%s) for file (%s).", r.Backend(), r.File()))
					return completeJson(ViperIDEProtocol.CacheFlushReject_format(), func() *CacheFlushReject {
						return NewCacheFlushReject(fmt.Sprintf("The cache does not exist for tool (%s) for file (%s).", r.Backend(), r.File()))
					})
				})
			})
		})
		return akkahttp.Concat(append([]akkahttp.Route{flushAll, flushFile}, x.optionalAlloyRoutes()...)...)
	})
}
