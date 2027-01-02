// Source: deps akkahttp (library stand-in, not a Viper source file)

package akkahttp

import (
	"errors"
	"fmt"
	"net/http"
	"slices"
	"strings"

	"gobra-direct/viper/rt"
)

// Rejection is a reason why a route did not handle a request.
type Rejection interface{ isRejection() }

type methodRejection struct{ supported string }
type malformedRequestContentRejection struct{ cause error }
type unacceptedResponseContentTypeRejection struct{ supported string }
type unsupportedRequestContentTypeRejection struct{ supported, actual string }
type validationRejection struct{ message string }
type transformationRejection struct {
	transform func([]Rejection) []Rejection
}

func (methodRejection) isRejection()                        {}
func (malformedRequestContentRejection) isRejection()       {}
func (unacceptedResponseContentTypeRejection) isRejection() {}
func (unsupportedRequestContentTypeRejection) isRejection() {}
func (validationRejection) isRejection()                    {}
func (transformationRejection) isRejection()                {}

// entityStreamSizeException is akka.http.scaladsl.model.EntityStreamSizeException.
type entityStreamSizeException struct{ rt.RuntimeException }

// newEntityStreamSizeException takes the Content-Length, or a negative number for a chunked entity.
func newEntityStreamSizeException(contentLength int64) *entityStreamSizeException {
	actualSize := "while streaming"
	if contentLength >= 0 {
		actualSize = fmt.Sprint(contentLength)
	}
	return &entityStreamSizeException{rt.RuntimeException{Throwable: rt.NewThrowable(
		"akka.http.scaladsl.model.EntityStreamSizeException",
		fmt.Sprintf("EntityStreamSizeException: incoming entity size (%s) exceeded size limit (%d bytes)! "+
			"This may have been a parser limit (set via `akka.http.[server|client].parsing.max-content-length`), "+
			"a decoder limit (set via `akka.http.routing.decode-max-size`), "+
			"or a custom limit set with `withSizeLimit`.", actualSize, maxContentLength))}}
}

func textResponse(status int, text string) *HttpResponse {
	return &HttpResponse{status: status, contentType: "text/plain; charset=UTF-8", body: []byte(text)}
}

// applyTransformations is RejectionHandler.applyTransformations.
func applyTransformations(rejections []Rejection) []Rejection {
	var remaining []Rejection // without duplicates
	for _, r := range rejections {
		if _, ok := r.(transformationRejection); !ok && !slices.Contains(remaining, r) {
			remaining = append(remaining, r)
		}
	}
	for _, t := range rt.CollectType[transformationRejection](rejections) {
		remaining = t.transform(remaining)
	}
	return remaining
}

// handleRejections is RejectionHandler.default: the first kind of rejection
// below that occurs determines the response.
func handleRejections(all []Rejection) *HttpResponse {
	rejections := applyTransformations(all)
	if len(rejections) == 0 {
		return textResponse(http.StatusNotFound, "The requested resource could not be found.")
	}
	if rs := rt.CollectType[methodRejection](rejections); len(rs) > 0 {
		names := strings.Join(rt.Map1(rs, func(r methodRejection) string { return r.supported }), ", ")
		response := textResponse(http.StatusMethodNotAllowed, "HTTP method not allowed, supported methods: "+names)
		response.allow = names
		return response
	}
	if rs := rt.CollectType[malformedRequestContentRejection](rejections); len(rs) > 0 {
		status := http.StatusBadRequest
		if tooLarge := (*entityStreamSizeException)(nil); errors.As(rs[0].cause, &tooLarge) {
			status = http.StatusRequestEntityTooLarge
		}
		return textResponse(status, "The request content was malformed:\n"+throwableMessage(rs[0].cause))
	}
	if rs := rt.CollectType[unacceptedResponseContentTypeRejection](rejections); len(rs) > 0 {
		supported := rt.Map1(rs, func(r unacceptedResponseContentTypeRejection) string { return r.supported })
		return textResponse(http.StatusNotAcceptable,
			"Resource representation is only available with these types:\n"+strings.Join(supported, "\n"))
	}
	if rs := rt.CollectType[unsupportedRequestContentTypeRejection](rejections); len(rs) > 0 {
		supported := rt.Map1(rs, func(r unsupportedRequestContentTypeRejection) string { return r.supported })
		return textResponse(http.StatusUnsupportedMediaType,
			"The request's Content-Type ["+rs[0].actual+"] is not supported. Expected:\n"+strings.Join(supported, " or "))
	}
	return textResponse(http.StatusBadRequest, rt.CollectType[validationRejection](rejections)[0].message)
}
