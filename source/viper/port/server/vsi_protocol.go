// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/vsi/Protocol.scala

package server

import (

	"gobra-direct/viper/rt"
)

// Protocol to communicate with QueueActor.
type TaskProtocolT struct{ _ byte }
var TaskProtocol = &TaskProtocolT{}

type BackendReport struct{ msg Envelope }
func NewBackendReport(msg Envelope) *BackendReport { return &BackendReport{msg:msg} }
func (r *BackendReport) Msg() Envelope { return r.msg }
func (*BackendReport) ProductPrefix() string { return "BackendReport" }
func (r *BackendReport) ProductElements() []any { return []any{r.msg} }

type FinalBackendReport struct{ success bool }
func NewFinalBackendReport(success bool) *FinalBackendReport { return &FinalBackendReport{success:success} }
func (r *FinalBackendReport) Success() bool { return r.success }
func (*FinalBackendReport) ProductPrefix() string { return "FinalBackendReport" }
func (r *FinalBackendReport) ProductElements() []any { return []any{r.success} }

type VerificationProtocolT struct{ _ byte }
var VerificationProtocol = &VerificationProtocolT{}

type StartProcessRequest[T,A any] interface {
	Is_StartProcessRequest()
	Task() MessageStreamingTask[T,A]
	Queue() SourceQueueWithComplete[Envelope]
	Publisher() Publisher[Envelope]
	Executor() VerificationExecutionContext
}

// Request Job Actor to execute an AST construction task
type ConstructAst[T,A any] struct {
	task MessageStreamingTask[T,A]
	queue SourceQueueWithComplete[Envelope]
	publisher Publisher[Envelope]
	executor VerificationExecutionContext
}
func NewConstructAst[T,A any](task MessageStreamingTask[T,A], queue SourceQueueWithComplete[Envelope], publisher Publisher[Envelope], executor VerificationExecutionContext) *ConstructAst[T,A] {
	return &ConstructAst[T,A]{task,queue,publisher,executor}
}
func (*ConstructAst[T,A]) Is_StartProcessRequest() {}
func (r *ConstructAst[T,A]) Task() MessageStreamingTask[T,A] { return r.task }
func (r *ConstructAst[T,A]) Queue() SourceQueueWithComplete[Envelope] { return r.queue }
func (r *ConstructAst[T,A]) Publisher() Publisher[Envelope] { return r.publisher }
func (r *ConstructAst[T,A]) Executor() VerificationExecutionContext { return r.executor }
func (*ConstructAst[T,A]) ProductPrefix() string { return "ConstructAst" }
func (r *ConstructAst[T,A]) ProductElements() []any { return []any{r.task,r.queue,r.publisher,r.executor} }

// Request Job Actor to execute a verification task
type Verify[T,A any] struct {
	task MessageStreamingTask[T,A]
	queue SourceQueueWithComplete[Envelope]
	publisher Publisher[Envelope]
	prevJobID rt.Option[*AstJobId]
	executor VerificationExecutionContext
}
func NewVerify[T,A any](task MessageStreamingTask[T,A], queue SourceQueueWithComplete[Envelope], publisher Publisher[Envelope], prevJobID rt.Option[*AstJobId], executor VerificationExecutionContext) *Verify[T,A] {
	return &Verify[T,A]{task,queue,publisher,prevJobID,executor}
}
func (*Verify[T,A]) Is_StartProcessRequest() {}
func (r *Verify[T,A]) Task() MessageStreamingTask[T,A] { return r.task }
func (r *Verify[T,A]) Queue() SourceQueueWithComplete[Envelope] { return r.queue }
func (r *Verify[T,A]) Publisher() Publisher[Envelope] { return r.publisher }
func (r *Verify[T,A]) Prev_job_id() rt.Option[*AstJobId] { return r.prevJobID }
func (r *Verify[T,A]) Executor() VerificationExecutionContext { return r.executor }
func (*Verify[T,A]) ProductPrefix() string { return "Verify" }
func (r *Verify[T,A]) ProductElements() []any { return []any{r.task,r.queue,r.publisher,r.prevJobID,r.executor} }

type StopProcessRequest interface { Is_StopProcessRequest() }

// Request Job Actor to stop its verification task
type StopAstConstructionT struct{ _ byte }
var StopAstConstruction = &StopAstConstructionT{}
func (*StopAstConstructionT) Is_StopProcessRequest() {}
func (*StopAstConstructionT) ProductPrefix() string { return "StopAstConstruction" }
func (*StopAstConstructionT) ProductElements() []any { return nil }

// Request Job Actor to stop its verification task
type StopVerificationT struct{ _ byte }
var StopVerification = &StopVerificationT{}
func (*StopVerificationT) Is_StopProcessRequest() {}
func (*StopVerificationT) ProductPrefix() string { return "StopVerification" }
func (*StopVerificationT) ProductElements() []any { return nil }

// the JobActor's reply to a [[StopProcessRequest]]
//
// @param interrupted whether an active task has been interrupted; false if there was nothing
//                    left to interrupt, i.e. the task already completed or none was submitted
// @param message human-readable description of the outcome
type StopProcessReply struct {
	interrupted bool
	message string
}
func NewStopProcessReply(interrupted bool,message string) *StopProcessReply {
	return &StopProcessReply{interrupted,message}
}
func (r *StopProcessReply) Interrupted() bool { return r.interrupted }
func (r *StopProcessReply) Message() string { return r.message }
func (*StopProcessReply) ProductPrefix() string { return "StopProcessReply" }
func (r *StopProcessReply) ProductElements() []any { return []any{r.interrupted,r.message} }

type RequestsT struct {
	verificationRequest_format RequestRootJSONFormat[*Requests_VerificationRequest]
	cacheResetRequest_format RequestRootJSONFormat[*Requests_CacheResetRequest]
}
var Requests = &RequestsT{
	verificationRequest_format:RequestRootJSONFormat[*Requests_VerificationRequest]{readVSIRequestVerification,writeVSIRequestVerification},
	cacheResetRequest_format:RequestRootJSONFormat[*Requests_CacheResetRequest]{readVSIRequestCacheReset,writeVSIRequestCacheReset},
}
type Requests_VerificationRequest struct{ arg string }
func NewRequests_VerificationRequest(arg string) *Requests_VerificationRequest { return &Requests_VerificationRequest{arg:arg} }
func (r *Requests_VerificationRequest) Arg() string { return r.arg }
func (*Requests_VerificationRequest) ProductPrefix() string { return "VerificationRequest" }
func (r *Requests_VerificationRequest) ProductElements() []any { return []any{r.arg} }
func (r *RequestsT) VerificationRequest_format() RequestRootJSONFormat[*Requests_VerificationRequest] { return r.verificationRequest_format }
func readVSIRequestVerification(b []byte) (*Requests_VerificationRequest,error) {
	v,err:=readRequestStrings(b,"arg")
	if err!=nil { return nil,err }
	return NewRequests_VerificationRequest(v[0]),nil
}
func writeVSIRequestVerification(r *Requests_VerificationRequest) ([]byte,error) {
	return writeRequestJSON(struct{ Arg string `json:"arg"` }{r.Arg()})
}

type Requests_CacheResetRequest struct{ backend, file string }
func NewRequests_CacheResetRequest(backend,file string) *Requests_CacheResetRequest { return &Requests_CacheResetRequest{backend,file} }
func (r *Requests_CacheResetRequest) Backend() string { return r.backend }
func (r *Requests_CacheResetRequest) File() string { return r.file }
func (*Requests_CacheResetRequest) ProductPrefix() string { return "CacheResetRequest" }
func (r *Requests_CacheResetRequest) ProductElements() []any { return []any{r.backend,r.file} }
func (r *RequestsT) CacheResetRequest_format() RequestRootJSONFormat[*Requests_CacheResetRequest] { return r.cacheResetRequest_format }
func readVSIRequestCacheReset(b []byte) (*Requests_CacheResetRequest,error) {
	v,err:=readRequestStrings(b,"backend","file")
	if err!=nil { return nil,err }
	return NewRequests_CacheResetRequest(v[0],v[1]),nil
}
func writeVSIRequestCacheReset(r *Requests_CacheResetRequest) ([]byte,error) {
	return writeRequestJSON(struct{ Backend string `json:"backend"`; File string `json:"file"` }{r.Backend(),r.File()})
}
