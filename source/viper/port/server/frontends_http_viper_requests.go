// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.


// Source: ViperServer src/main/scala/viper/server/frontends/http/ViperRequests.scala

package server

import (
	"bytes"
	"encoding/json"
	"fmt"
)

type ViperRequestsT struct {
	verificationRequest_format RequestRootJSONFormat[*VerificationRequest]
	cacheResetRequest_format RequestRootJSONFormat[*CacheResetRequest]
	generateStuff RequestRootJSONFormat[*AlloyGenerationRequest]
}

var ViperRequests = &ViperRequestsT{
	verificationRequest_format: RequestRootJSONFormat[*VerificationRequest]{parseVerificationRequest, writeVerificationRequest},
	cacheResetRequest_format: RequestRootJSONFormat[*CacheResetRequest]{parseCacheResetRequest, writeCacheResetRequest},
	generateStuff: RequestRootJSONFormat[*AlloyGenerationRequest]{parseAlloyGenerationRequest, writeAlloyGenerationRequest},
}

// Legacy verification request format.
// TODO: use JSon for submitting verification requests.
type VerificationRequest struct { arg string }
func NewVerificationRequest(arg string) *VerificationRequest { return &VerificationRequest{arg: arg} }
func (r *VerificationRequest) Arg() string { return r.arg }
func (*VerificationRequest) ProductPrefix() string { return "VerificationRequest" }
func (r *VerificationRequest) ProductElements() []any { return []any{r.arg} }

type CacheResetRequest struct { backend string; file string }
func NewCacheResetRequest(backend string, file string) *CacheResetRequest {
	return &CacheResetRequest{backend: backend, file: file}
}
func (r *CacheResetRequest) Backend() string { return r.backend }
func (r *CacheResetRequest) File() string { return r.file }
func (*CacheResetRequest) ProductPrefix() string { return "CacheResetRequest" }
func (r *CacheResetRequest) ProductElements() []any { return []any{r.backend, r.file} }

// Other requests go below this line.
type AlloyGenerationRequest struct { arg string; solver string }
func NewAlloyGenerationRequest(arg string, solver string) *AlloyGenerationRequest {
	return &AlloyGenerationRequest{arg: arg, solver: solver}
}
func (r *AlloyGenerationRequest) Arg() string { return r.arg }
func (r *AlloyGenerationRequest) Solver() string { return r.solver }
func (*AlloyGenerationRequest) ProductPrefix() string { return "AlloyGenerationRequest" }
func (r *AlloyGenerationRequest) ProductElements() []any { return []any{r.arg, r.solver} }

func (v *ViperRequestsT) VerificationRequest_format() RequestRootJSONFormat[*VerificationRequest] {
	return v.verificationRequest_format
}
func (v *ViperRequestsT) CacheResetRequest_format() RequestRootJSONFormat[*CacheResetRequest] {
	return v.cacheResetRequest_format
}
func (v *ViperRequestsT) GenerateStuff() RequestRootJSONFormat[*AlloyGenerationRequest] { return v.generateStuff }

// RequestRootJSONFormat is the Go translation of the read/write shape used by
// the three upstream RootJsonFormat values. HTTP marshalling consumes these.
type RequestRootJSONFormat[T any] struct {
	read func([]byte) (T, error)
	write func(T) ([]byte, error)
}
func (f RequestRootJSONFormat[T]) Read(b []byte) (T, error) { return f.read(b) }
func (f RequestRootJSONFormat[T]) Write(value T) ([]byte, error) { return f.write(value) }

// writeRequestJSON prints like spray-json, which does not escape HTML characters.
func writeRequestJSON(value any) ([]byte, error) {
	var out bytes.Buffer
	encoder := json.NewEncoder(&out)
	encoder.SetEscapeHTML(false)
	if err := encoder.Encode(value); err != nil { return nil, err }
	return bytes.TrimSuffix(out.Bytes(), []byte("\n")), nil
}
func readRequestStrings(b []byte, names ...string) ([]string, error) {
	var value json.RawMessage
	if err := json.Unmarshal(b, &value); err != nil { return nil, err }
	var object map[string]json.RawMessage
	if err := json.Unmarshal(value, &object); err != nil || object == nil {
		return nil, fmt.Errorf("Object expected in field '%s'", names[0])
	}
	values := make([]string, len(names))
	for i, name := range names {
		v, ok := object[name]
		if !ok { return nil, fmt.Errorf("Object is missing required member '%s'", name) }
		var s *string
		if err := json.Unmarshal(v, &s); err != nil || s == nil {
			return nil, fmt.Errorf("Expected String as JsString, but got %s", v)
		}
		values[i] = *s
	}
	return values, nil
}

func parseVerificationRequest(b []byte) (*VerificationRequest, error) {
	values, err := readRequestStrings(b, "arg")
	if err != nil { return nil, err }
	return NewVerificationRequest(values[0]), nil
}
func writeVerificationRequest(r *VerificationRequest) ([]byte, error) {
	return writeRequestJSON(struct{ Arg string `json:"arg"` }{r.Arg()})
}
func parseCacheResetRequest(b []byte) (*CacheResetRequest, error) {
	values, err := readRequestStrings(b, "backend", "file")
	if err != nil { return nil, err }
	return NewCacheResetRequest(values[0], values[1]), nil
}
func writeCacheResetRequest(r *CacheResetRequest) ([]byte, error) {
	return writeRequestJSON(struct{ Backend string `json:"backend"`; File string `json:"file"` }{r.Backend(), r.File()})
}
func parseAlloyGenerationRequest(b []byte) (*AlloyGenerationRequest, error) {
	values, err := readRequestStrings(b, "arg", "solver")
	if err != nil { return nil, err }
	return NewAlloyGenerationRequest(values[0], values[1]), nil
}
func writeAlloyGenerationRequest(r *AlloyGenerationRequest) ([]byte, error) {
	return writeRequestJSON(struct{ Arg string `json:"arg"`; Solver string `json:"solver"` }{r.Arg(), r.Solver()})
}
