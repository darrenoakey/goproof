// Stand-in for akka-http 10.2.1 as used by ViperServer. The API is documented in API.md.
//
// Source: deps akkahttp (library stand-in, not a Viper source file)

package akkahttp

import (
	"errors"
	"net/url"
	"strings"

	"gobra-direct/viper/rt"
)

// Future is the part of scala.concurrent.Future that the directives need.
type Future[T any] interface {
	Done() <-chan struct{}
	// Value waits for completion. The error is nil on success.
	Value() (T, error)
}

// RequestContext is the request together with the part of its path that is not matched yet.
type RequestContext struct {
	method        string
	uri           string
	contentType   string // as rendered by akka-http; empty if there is neither an entity nor a Content-Type
	acceptsJson   bool
	entity        []byte
	entityErr     error // set if the entity could not be read completely
	unmatchedPath []pathElement
}

// RouteResult is RouteResult.Complete if response is set, and RouteResult.Rejected otherwise.
type RouteResult struct {
	response   *HttpResponse
	rejections []Rejection
}

// Route handles a request. A panic is a failed Future[RouteResult].
type Route func(ctx *RequestContext) RouteResult

func reject(rejections ...Rejection) RouteResult { return RouteResult{rejections: rejections} }

// cancelRejections removes the rejections selected by cancelled, including those of alternative
// routes: it adds a TransformationRejection which the rejection handler applies to all of them.
func cancelRejections(result RouteResult, cancelled func(Rejection) bool) RouteResult {
	if result.response != nil {
		return result
	}
	transformation := transformationRejection{func(all []Rejection) []Rejection {
		return rt.Filter(all, func(r Rejection) bool { return !cancelled(r) })
	}}
	return reject(rt.Concat(result.rejections, []Rejection{transformation})...)
}

// Concat is concat(routes) and `~`: the first route that does not reject the request wins.
func Concat(routes ...Route) Route {
	return func(ctx *RequestContext) RouteResult {
		var rejections []Rejection
		for _, route := range routes {
			result := route(ctx)
			if result.response != nil {
				return result
			}
			rejections = append(rejections, result.rejections...)
		}
		return reject(rejections...)
	}
}

func method(name string, inner func() Route) Route {
	return func(ctx *RequestContext) RouteResult {
		if ctx.method != name {
			return reject(methodRejection{supported: name})
		}
		return cancelRejections(inner()(ctx), func(r Rejection) bool {
			_, ok := r.(methodRejection)
			return ok
		})
	}
}

// Get is get { inner }.
func Get(inner func() Route) Route { return method("GET", inner) }

// Post is post { inner }.
func Post(inner func() Route) Route { return method("POST", inner) }

// Complete is complete(m); m is evaluated for each request.
func Complete(m func() ToResponseMarshallable) Route {
	return func(ctx *RequestContext) RouteResult { return m().respond(ctx) }
}

// OnComplete is onComplete(future) { inner }. The error passed to inner is nil on Success.
func OnComplete[T any](future func() Future[T], inner func(T, error) Route) Route {
	return func(ctx *RequestContext) RouteResult {
		f := future()
		<-f.Done()
		value, err := f.Value()
		return inner(value, err)(ctx)
	}
}

// OnSuccess is onSuccess(future) { inner }. A failure of the future fails the request.
func OnSuccess[T any](future func() Future[T], inner func(T) Route) Route {
	return OnComplete(future, func(value T, err error) Route {
		if err != nil {
			panic(err)
		}
		return inner(value)
	})
}

// Unmarshaller is FromRequestUnmarshaller[T] for entities of type application/json.
type Unmarshaller[T any] struct {
	read func([]byte) (T, error)
}

// As is as[T] with the unmarshaller that SprayJsonSupport derives from a RootJsonReader[T].
// read gets the parsed JsValue in the form of its compactPrint.
func As[T any](read func([]byte) (T, error)) Unmarshaller[T] { return Unmarshaller[T]{read: read} }

func (um Unmarshaller[T]) unmarshal(ctx *RequestContext) (value T, rejection Rejection) {
	if mediaType, _, _ := strings.Cut(ctx.contentType, ";"); mediaType != "" && mediaType != applicationJson {
		return value, unsupportedRequestContentTypeRejection{supported: applicationJson, actual: ctx.contentType}
	}
	if ctx.entityErr != nil {
		return value, malformedRequestContentRejection{ctx.entityErr}
	}
	value, err := rt.Try(func() T {
		json, err := parseJson(ctx.entity)
		if err != nil {
			panic(err)
		}
		v, err := um.read([]byte(CompactPrint(json)))
		if err != nil {
			panic(err)
		}
		return v
	})
	if illegalArgument := (*rt.IllegalArgumentException)(nil); errors.As(err, &illegalArgument) {
		return value, validationRejection{illegalArgument.GetMessage()}
	}
	if err != nil {
		return value, malformedRequestContentRejection{err}
	}
	return value, nil
}

// Entity is entity(um) { inner }.
func Entity[T any](um Unmarshaller[T], inner func(T) Route) Route {
	return func(ctx *RequestContext) RouteResult {
		value, rejection := um.unmarshal(ctx)
		if rejection != nil {
			return reject(rejection)
		}
		return cancelRejections(inner(value)(ctx), func(r Rejection) bool {
			_, ok := r.(unsupportedRequestContentTypeRejection)
			return ok
		})
	}
}

// --- Path matching ---

// pathElement is a slash or a non-empty, percent-decoded segment.
type pathElement struct {
	slash   bool
	segment string
}

func parsePath(escaped string) ([]pathElement, error) {
	var path []pathElement
	for i, part := range strings.Split(escaped, "/") {
		if i > 0 {
			path = append(path, pathElement{slash: true})
		}
		if part == "" {
			continue
		}
		segment, err := url.PathUnescape(part)
		if err != nil {
			return nil, err
		}
		path = append(path, pathElement{segment: segment})
	}
	return path, nil
}

func dropSlash(path []pathElement) ([]pathElement, bool) {
	if len(path) == 0 || !path[0].slash {
		return nil, false
	}
	return path[1:], true
}

// dropFromSegment removes the first n bytes of the segment at the head of path.
func dropFromSegment(path []pathElement, n int) []pathElement {
	rest := path[0].segment[n:]
	if rest == "" {
		return path[1:]
	}
	return rt.Prepend(pathElement{segment: rest}, path[1:])
}

// PathMatcher0 matches a prefix of a path without extracting a value.
type PathMatcher0 struct {
	match func(path []pathElement) (rest []pathElement, ok bool)
}

// PathMatcher1 matches a prefix of a path and extracts one value.
type PathMatcher1[T any] struct {
	match func(path []pathElement) (rest []pathElement, value T, ok bool)
}

// PathMatcher is the implicit conversion of a string to a matcher for (the start of) a segment.
func PathMatcher(segment string) PathMatcher0 {
	return PathMatcher0{func(path []pathElement) ([]pathElement, bool) {
		if len(path) == 0 || path[0].slash || !strings.HasPrefix(path[0].segment, segment) {
			return nil, false
		}
		return dropFromSegment(path, len(segment)), true
	}}
}

// Slash is m / that for a matcher that extracts a value.
func (m PathMatcher0) Slash[T any](that PathMatcher1[T]) PathMatcher1[T] {
	return PathMatcher1[T]{func(path []pathElement) (rest []pathElement, value T, ok bool) {
		if rest, ok = m.match(path); !ok {
			return
		}
		if rest, ok = dropSlash(rest); !ok {
			return
		}
		return that.match(rest)
	}}
}

// Slash0 is m / that for a matcher that extracts nothing.
func (m PathMatcher0) Slash0(that PathMatcher0) PathMatcher0 {
	return PathMatcher0{func(path []pathElement) (rest []pathElement, ok bool) {
		if rest, ok = m.match(path); !ok {
			return
		}
		if rest, ok = dropSlash(rest); !ok {
			return
		}
		return that.match(rest)
	}}
}

// IntNumber matches decimal digits and extracts their value. It does not match numbers above Int.MaxValue.
var IntNumber = PathMatcher1[int]{func(path []pathElement) ([]pathElement, int, bool) {
	const max = 1<<31 - 1
	if len(path) == 0 {
		return nil, 0, false
	}
	segment, value, n := path[0].segment, 0, 0
	for n < len(segment) && '0' <= segment[n] && segment[n] <= '9' {
		value = value*10 + int(segment[n]-'0')
		if value > max {
			return nil, 0, false
		}
		n++
	}
	if n == 0 {
		return nil, 0, false
	}
	return dropFromSegment(path, n), value, true
}}

// Path is path(pm) { inner }: pm has to match the complete unmatched path after its leading slash.
func Path(pm PathMatcher0, inner func() Route) Route {
	extracting := PathMatcher1[struct{}]{func(path []pathElement) ([]pathElement, struct{}, bool) {
		rest, ok := pm.match(path)
		return rest, struct{}{}, ok
	}}
	return Path1(extracting, func(struct{}) Route { return inner() })
}

// Path1 is path(pm) { value => inner }.
func Path1[T any](pm PathMatcher1[T], inner func(T) Route) Route {
	return func(ctx *RequestContext) RouteResult {
		path, ok := dropSlash(ctx.unmatchedPath)
		if !ok {
			return reject()
		}
		rest, value, ok := pm.match(path)
		if !ok || len(rest) != 0 {
			return reject()
		}
		matched := *ctx
		matched.unmatchedPath = rest
		return inner(value)(&matched)
	}
}
