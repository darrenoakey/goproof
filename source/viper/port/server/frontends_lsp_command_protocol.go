// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/lsp/CommandProtocol.scala

package server

// This file contains custom LSP commands.
//
// There exists a similar file in the Viper IDE client, called 'ViperProtocol.ts', that should
// contain the same set of commands. The set of commands in both files should be kept in sync.
type C2S_CommandsT struct{ _ byte }
var C2S_Commands = &C2S_CommandsT{}
func (*C2S_CommandsT) GetVersion() string { return "GetVersion" }
func (*C2S_CommandsT) Verify() string { return "Verify" }
func (*C2S_CommandsT) StopVerification() string { return "StopVerification" }
func (*C2S_CommandsT) GetLanguageServerUrl() string { return "GetLanguageServerUrl" }
// final val ShowHeap = "ShowHeap"
// final val GetExecutionTrace = "GetExecutionTrace"
func (*C2S_CommandsT) RemoveDiagnostics() string { return "RemoveDiagnostics" }
func (*C2S_CommandsT) GetViperFileEndings() string { return "GetViperFileEndings" }
func (*C2S_CommandsT) SetupProject() string { return "SetupProject" }
func (*C2S_CommandsT) FlushCache() string { return "FlushCache" }
func (*C2S_CommandsT) GetIdentifier() string { return "GetIdentifier" }
func (*C2S_CommandsT) GetRange() string { return "GetRange" }

type S2C_CommandsT struct{ _ byte }
var S2C_Commands = &S2C_CommandsT{}
func (*S2C_CommandsT) StateChange() string { return "StateChange" }
func (*S2C_CommandsT) Log() string { return "Log" }
func (*S2C_CommandsT) Hint() string { return "Hint" }
func (*S2C_CommandsT) VerificationNotStarted() string { return "VerificationNotStarted" }
// final val StopDebugging = "StopDebugging"
// final val StepsAsDecorationOptions = "StepsAsDecorationOptions"
// final val HeapGraph = "HeapGraph"
func (*S2C_CommandsT) UnhandledViperServerMessageType() string { return "UnhandledViperServerMessageType" }
