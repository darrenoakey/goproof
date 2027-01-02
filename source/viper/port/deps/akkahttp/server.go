// Source: deps akkahttp (library stand-in, not a Viper source file)

package akkahttp

import (
	"errors"
	"io"
	"log"
	"net"
	"net/http"
	"net/url"
	"strconv"
	"strings"
	"sync"
	"time"

	"gobra-direct/viper/rt"
)

const (
	// serverHeader and requestTimeout are set in ViperServer's application.conf, which
	// also disables the idle timeout.
	serverHeader   = "akka-http/10.2.1"
	requestTimeout = 5 * time.Second
	// maxContentLength is the default of akka.http.server.parsing.max-content-length.
	maxContentLength = 8 << 20
	// The defaults of max-uri-length, max-method-length and max-header-count.
	maxUriLength    = 2048
	maxMethodLength = 16
	maxHeaderCount  = 64
)

// UnitFuture is a Future[Done]. Failure waits for completion and returns nil on success.
type UnitFuture interface {
	Done() <-chan struct{}
	Failure() any
}

// completedFuture is a Future that is completed on creation.
type completedFuture[T any] struct {
	done  chan struct{}
	value T
	err   error
}

func newCompletedFuture[T any](value T, err error) *completedFuture[T] {
	f := &completedFuture[T]{done: make(chan struct{}), value: value, err: err}
	close(f.done)
	return f
}
func (f *completedFuture[T]) Done() <-chan struct{} { return f.done }
func (f *completedFuture[T]) Value() (T, error)     { return f.value, f.err }
func (f *completedFuture[T]) Failure() any {
	if f.err != nil {
		return f.err
	}
	return nil
}

// HttpExt is the Http extension of an actor system.
type HttpExt struct{ _ byte }

// Http is Http()(system). Requests run on goroutines, so nothing is taken from the actor system.
func Http(system any) *HttpExt { return &HttpExt{} }

// ServerBuilder is akka.http.scaladsl.ServerBuilder.
type ServerBuilder struct {
	host string
	port int
}

// NewServerAt is newServerAt(interface, port). Port 0 selects a free port.
func (*HttpExt) NewServerAt(host string, port int) *ServerBuilder { return &ServerBuilder{host, port} }

// BindFailedException is akka.stream.BindFailedException.
type BindFailedException struct{ rt.RuntimeException }

func newBindFailedException(cause error) *BindFailedException {
	t := rt.NewThrowable("akka.stream.BindFailedException", "Bind failed because of "+cause.Error())
	t.Cause = cause
	return &BindFailedException{rt.RuntimeException{Throwable: t}}
}

// BindFlow is bindFlow(route): it starts to serve route, sealed with the default handlers.
func (b *ServerBuilder) BindFlow(route Route) Future[*ServerBinding] {
	listener, err := net.Listen("tcp", net.JoinHostPort(b.host, strconv.Itoa(b.port)))
	if err != nil {
		return newCompletedFuture[*ServerBinding](nil, newBindFailedException(err))
	}
	binding := &ServerBinding{listener: listener, server: &http.Server{
		Handler:                      routeHandler{route},
		DisableGeneralOptionsHandler: true, // the route also handles OPTIONS *
	}}
	go func() {
		// Serve returns when Unbind closes the listener.
		if err := binding.server.Serve(listener); !errors.Is(err, net.ErrClosed) {
			log.Printf("HTTP server on %s stopped: %v", listener.Addr(), err)
		}
	}()
	return newCompletedFuture(binding, nil)
}

// ServerBinding is Http.ServerBinding.
type ServerBinding struct {
	listener net.Listener
	server   *http.Server
	once     sync.Once
	unbound  UnitFuture
}

// InetSocketAddress is the part of java.net.InetSocketAddress that is used.
type InetSocketAddress struct{ port int }

func (a InetSocketAddress) GetPort() int { return a.port }

// LocalAddress is the address the server is bound to.
func (b *ServerBinding) LocalAddress() InetSocketAddress {
	return InetSocketAddress{b.listener.Addr().(*net.TCPAddr).Port}
}

// Unbind stops accepting connections and releases the port. Requests in progress, such as the
// one that triggered the shutdown, still complete; their connections are closed afterwards.
// Akka leaves the connections open until the actor system terminates, which does not exist here.
func (b *ServerBinding) Unbind() UnitFuture {
	b.once.Do(func() {
		err := b.listener.Close()
		b.server.SetKeepAlivesEnabled(false)
		b.unbound = newCompletedFuture(struct{}{}, err)
	})
	return b.unbound
}

// routeHandler is Route.toFlow(route).
type routeHandler struct{ route Route }

func (h routeHandler) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	if response := checkRequest(r); response != nil {
		writeAndClose(w, response)
		return
	}
	target := r.URL
	if target.IsAbs() {
		target = target.ResolveReference(target) // removes the dot segments
	}
	path, err := parsePath(target.EscapedPath())
	if err != nil {
		writeAndClose(w, textResponse(http.StatusBadRequest, "Illegal request-target: "+err.Error()))
		return
	}
	contentType := ""
	if r.ContentLength != 0 {
		contentType = "application/octet-stream"
	}
	for _, header := range r.Header.Values("Content-Type") {
		if rendered, ok := renderContentType(header); ok {
			contentType = rendered
		}
	}
	// The request timeout starts at the end of the request, so read the entity first.
	entity, entityErr := io.ReadAll(http.MaxBytesReader(w, r.Body, maxContentLength))
	if tooLarge := (*http.MaxBytesError)(nil); errors.As(entityErr, &tooLarge) {
		entityErr = newEntityStreamSizeException(r.ContentLength)
	} else if errors.Is(entityErr, io.ErrUnexpectedEOF) {
		entityErr = errors.New("Entity stream truncation. The HTTP parser was receiving an entity when the " +
			"underlying connection was closed unexpectedly.")
	}
	ctx := &RequestContext{
		method:        r.Method,
		uri:           target.EscapedPath(),
		contentType:   contentType,
		acceptsJson:   acceptsMediaType(r.Header.Values("Accept"), applicationJson) && acceptsUtf8(r.Header.Values("Accept-Charset")),
		entity:        entity,
		entityErr:     entityErr,
		unmatchedPath: path,
	}
	result := make(chan *HttpResponse, 1)
	go func() { result <- h.runSealed(ctx) }()
	timeout := time.NewTimer(requestTimeout)
	defer timeout.Stop()
	select {
	case response := <-result:
		writeResponse(w, ctx, response)
	case <-timeout.C:
		// The route keeps running, but its response is discarded.
		log.Printf("Request timeout encountered for request [%s %s]", ctx.method, ctx.uri)
		writeAndClose(w, textResponse(http.StatusServiceUnavailable,
			"The server was not able to produce a timely response to your request.\r\nPlease try again in a short while!"))
	}
}

// checkRequest returns the response to a request that the HTTP parser of akka-http rejects, although
// net/http accepts it, and nil for all other requests.
func checkRequest(r *http.Request) *HttpResponse {
	entityAccepted := true
	switch r.Method {
	case "GET", "POST", "PUT", "PATCH", "DELETE", "OPTIONS":
	case "HEAD", "TRACE", "CONNECT":
		entityAccepted = false
	default:
		status := http.StatusNotImplemented
		if len(r.Method) >= maxMethodLength {
			status = http.StatusBadRequest
		}
		return textResponse(status, "Unsupported HTTP method")
	}
	if len(r.RequestURI) > maxUriLength {
		return textResponse(http.StatusRequestURITooLong,
			"URI length exceeds the configured limit of "+strconv.Itoa(maxUriLength)+" characters from "+r.RemoteAddr)
	}
	if i := illegalTargetIndex(r.RequestURI); i >= 0 {
		return textResponse(http.StatusBadRequest, "Illegal request-target: Invalid input '"+r.RequestURI[i:i+1]+"'")
	}
	headerCount := 1 + len(r.TransferEncoding) // net/http removes Host and Transfer-Encoding
	for _, values := range r.Header {
		headerCount += len(values)
	}
	if headerCount >= maxHeaderCount {
		return textResponse(http.StatusBadRequest,
			"HTTP message contains more than the configured limit of "+strconv.Itoa(maxHeaderCount)+" headers")
	}
	contentType := ""
	for _, header := range r.Header.Values("Content-Type") {
		rendered, ok := renderContentType(header)
		if ok && contentType != "" && rendered != contentType {
			return textResponse(http.StatusBadRequest, "HTTP message must not contain more than one Content-Type header")
		}
		if ok {
			contentType = rendered
		}
	}
	if r.Method == "CONNECT" {
		return textResponse(http.StatusBadRequest, "CONNECT requests are not supported")
	}
	if !entityAccepted && r.ContentLength != 0 {
		return textResponse(http.StatusUnprocessableEntity, r.Method+" requests must not have an entity")
	}
	return nil
}

// illegalTargetIndex is the index of the first character of an origin-form request target that the
// strict URI parsing mode does not allow, or -1.
func illegalTargetIndex(target string) int {
	if !strings.HasPrefix(target, "/") {
		return -1
	}
	query := false
	for i := 0; i < len(target); i++ {
		switch c := target[i]; {
		case 'a' <= c && c <= 'z' || 'A' <= c && c <= 'Z' || '0' <= c && c <= '9' || strings.IndexByte("-._~!$&'()*+,;=:@/", c) >= 0:
		case c == '?':
			query = true
		case c == '%' && query:
			if _, err := url.QueryUnescape(target[i:min(i+3, len(target))]); err != nil {
				return i
			}
		case c == '%': // net/http has checked the path
		default:
			return i
		}
	}
	return -1
}

// runSealed is Route.seal(route) with the default rejection and exception handlers.
func (h routeHandler) runSealed(ctx *RequestContext) *HttpResponse {
	response, thrown := rt.Try(func() *HttpResponse {
		result := h.route(ctx)
		if result.response != nil {
			return result.response
		}
		return handleRejections(result.rejections)
	})
	if thrown != nil {
		log.Printf("Error during processing of request: '%s'. Completing with 500 Internal Server Error response. "+
			"To change default exception handling behavior, provide a custom ExceptionHandler.", throwableMessage(thrown))
		return textResponse(http.StatusInternalServerError, "There was an internal server error.")
	}
	return response
}

// writeAndClose sends a strict response and closes the connection.
func writeAndClose(w http.ResponseWriter, response *HttpResponse) {
	w.Header().Set("Connection", "close")
	writeResponse(w, nil, response)
}

// writeResponse sends response; ctx is only needed for a stream.
func writeResponse(w http.ResponseWriter, ctx *RequestContext, response *HttpResponse) {
	header := w.Header()
	header.Set("Server", serverHeader)
	header.Set("Content-Type", response.contentType)
	if response.allow != "" {
		header.Set("Allow", response.allow)
	}
	if response.stream == nil {
		header.Set("Content-Length", strconv.Itoa(len(response.body)))
		w.WriteHeader(response.status)
		w.Write(response.body) // fails only if the client is gone
		return
	}
	w.WriteHeader(response.status)
	flush := func() {
		if err := http.NewResponseController(w).Flush(); err != nil {
			panic(err)
		}
	}
	_, failure := rt.Try(func() struct{} {
		flush()
		err := response.stream(func(chunk ByteString) {
			if chunk == "" {
				return // an empty chunk would end the entity
			}
			// A failed write means that the client is gone; the panic cancels the stream.
			if _, err := io.WriteString(w, string(chunk)); err != nil {
				panic(err)
			}
			flush()
		})
		if err != nil {
			panic(err)
		}
		return struct{}{}
	})
	if failure != nil {
		log.Printf("Response stream for [%s %s] failed with '%s'. Aborting connection.",
			ctx.method, ctx.uri, throwableMessage(failure))
		// Close the connection without the final chunk, so that the client notices the failure.
		panic(http.ErrAbortHandler)
	}
}
