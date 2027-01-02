// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/IdeLanguageClient.scala

package server

import (
	"encoding/json"

	"gobra-direct/viper/deps/lsp4j"
	"gobra-direct/viper/server/core"
)

type IdeLanguageClient interface {
	lsp4j.LanguageClient

	// @JsonRequest(C2S_Commands.GetIdentifier)
	RequestIdentifier(pos *LSPPosition) JobFuture[*GetIdentifierResponse]

	// @JsonRequest(C2S_Commands.GetRange)
	RequestRange(pos *LSPRange) JobFuture[*GetRangeResponse]

	// @JsonRequest(C2S_Commands.GetViperFileEndings)
	RequestVprFileEndings() JobFuture[*GetViperFileEndingsResponse]

	// @JsonRequest(C2S_Commands.SetupProject)
	RequestSetupProject(param *SetupProjectParams) UnitFuture

	// @JsonNotification(S2C_Commands.Log)
	NotifyLog(param *LogParams)

	// @JsonNotification(S2C_Commands.Hint)
	NotifyHint(param *HintMessage)

	// @JsonNotification(S2C_Commands.UnhandledViperServerMessageType)
	NotifyUnhandledViperServerMessage(params *UnhandledViperServerMessageTypeParams)

	// @JsonNotification(S2C_Commands.VerificationNotStarted)
	NotifyVerificationNotStarted(params *VerificationNotStartedParams)

	// @JsonNotification(S2C_Commands.StateChange)
	NotifyStateChanged(params *StateChangeParams)
}

// ideLanguageClientProxy is the object that LSP4J creates reflectively from classOf[IdeLanguageClient]
// (ServiceEndpoints.toServiceObject): each annotated member sends its message to the remote endpoint.
type ideLanguageClientProxy struct {
	lsp4j.LanguageClient // the members inherited from LanguageClient
	endpoint             lsp4j.Endpoint
}

func newIdeLanguageClientProxy(endpoint lsp4j.Endpoint) IdeLanguageClient {
	return &ideLanguageClientProxy{LanguageClient: lsp4j.NewLanguageClientProxy(endpoint), endpoint: endpoint}
}

// ideLanguageClientRequest sends a request and decodes its result; a JSON null is a nil response.
func ideLanguageClientRequest[R any](endpoint lsp4j.Endpoint, method string, param any) JobFuture[*R] {
	var response JobFuture[json.RawMessage] = endpoint.Request(method, param)
	return jobFutureMap(core.OnCallingThread, response, func(raw json.RawMessage) *R {
		var result *R
		if err := lsp4j.Decode(raw, &result); err != nil {
			panic(err)
		}
		return result
	})
}

func (p *ideLanguageClientProxy) RequestIdentifier(pos *LSPPosition) JobFuture[*GetIdentifierResponse] {
	return ideLanguageClientRequest[GetIdentifierResponse](p.endpoint, C2S_Commands.GetIdentifier(), pos)
}

func (p *ideLanguageClientProxy) RequestRange(pos *LSPRange) JobFuture[*GetRangeResponse] {
	return ideLanguageClientRequest[GetRangeResponse](p.endpoint, C2S_Commands.GetRange(), pos)
}

func (p *ideLanguageClientProxy) RequestVprFileEndings() JobFuture[*GetViperFileEndingsResponse] {
	return ideLanguageClientRequest[GetViperFileEndingsResponse](p.endpoint, C2S_Commands.GetViperFileEndings(), nil)
}

func (p *ideLanguageClientProxy) RequestSetupProject(param *SetupProjectParams) UnitFuture {
	var response JobFuture[json.RawMessage] = p.endpoint.Request(C2S_Commands.SetupProject(), param)
	return lspUnitResult{jobFutureMap(core.OnCallingThread, response, func(json.RawMessage) struct{} { return struct{}{} })}
}

func (p *ideLanguageClientProxy) NotifyLog(param *LogParams) {
	p.endpoint.Notify(S2C_Commands.Log(), param)
}

func (p *ideLanguageClientProxy) NotifyHint(param *HintMessage) {
	p.endpoint.Notify(S2C_Commands.Hint(), param)
}

func (p *ideLanguageClientProxy) NotifyUnhandledViperServerMessage(params *UnhandledViperServerMessageTypeParams) {
	p.endpoint.Notify(S2C_Commands.UnhandledViperServerMessageType(), params)
}

func (p *ideLanguageClientProxy) NotifyVerificationNotStarted(params *VerificationNotStartedParams) {
	p.endpoint.Notify(S2C_Commands.VerificationNotStarted(), params)
}

func (p *ideLanguageClientProxy) NotifyStateChanged(params *StateChangeParams) {
	p.endpoint.Notify(S2C_Commands.StateChange(), params)
}
