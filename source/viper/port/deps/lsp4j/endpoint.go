// JSON-RPC endpoints of org.eclipse.lsp4j.jsonrpc: RemoteEndpoint and GenericEndpoint. The API is documented in API.md.
//
// Source: deps lsp4j (library stand-in, not a Viper source file)

package lsp4j

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"os"
	"reflect"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"time"

	"gobra-direct/viper/rt"
)

const cancelMethod = "$/cancelRequest"

// Codes of ResponseErrorCode.
const (
	codeParseError       = -32700
	codeMethodNotFound   = -32601
	codeInternalError    = -32603
	codeRequestCancelled = -32800
)

const (
	remoteEndpointClass  = "org.eclipse.lsp4j.jsonrpc.RemoteEndpoint"
	genericEndpointClass = "org.eclipse.lsp4j.jsonrpc.services.GenericEndpoint"

	jsonRpcException      = "org.eclipse.lsp4j.jsonrpc.JsonRpcException"
	completionException   = "java.util.concurrent.CompletionException"
	cancellationException = "java.util.concurrent.CancellationException"
	invocationTarget      = "java.lang.reflect.InvocationTargetException"
	socketException       = "java.net.SocketException"
	socketTimeout         = "java.net.SocketTimeoutException"
	ioExceptionClass      = "java.io.IOException"
)

const messageNotParsed = "Message could not be parsed."

// logMessage writes to standard error in the default format of java.util.logging. The source is the class and the
// method that logs; thrown may be nil.
func logMessage(level, source, message string, thrown error) {
	var out strings.Builder
	out.WriteString(time.Now().Format("Jan 02, 2006 3:04:05 PM") + " " + source + "\n" + level + ": " + message + "\n")
	if thrown != nil {
		rt.PrintStackTrace(&out, thrown)
		out.WriteString("\n")
	}
	io.WriteString(os.Stderr, out.String())
}

// ResponseError is the error of a response.
type ResponseError struct {
	code    int
	message string
	data    any
}

func (e *ResponseError) GetCode() int       { return e.code }
func (e *ResponseError) GetMessage() string { return e.message }

// GetData is the additional information: nil, or JSON if the error was received.
func (e *ResponseError) GetData() any { return e.data }
func (e *ResponseError) String() string {
	encoded, err := encodeJSON(e)
	if err != nil {
		return e.message
	}
	return prettyString(encoded)
}

// ResponseErrorException carries a ResponseError. A request fails with it if the response is an error, and the future
// of a service member may fail with it to answer with that error.
type ResponseErrorException struct {
	rt.Throwable
	responseError *ResponseError
}

func newResponseErrorException(e *ResponseError) *ResponseErrorException {
	return &ResponseErrorException{
		Throwable:     rt.NewThrowable("org.eclipse.lsp4j.jsonrpc.ResponseErrorException", e.message),
		responseError: e,
	}
}

func (e *ResponseErrorException) GetResponseError() *ResponseError { return e.responseError }

// newMessageIssueException is the failure of a request whose response could not be read.
func newMessageIssueException() error {
	return rt.NewThrowableOf("org.eclipse.lsp4j.jsonrpc.MessageIssueException", messageNotParsed)
}

// Endpoint sends messages to the other side. Params nil stands for a method without parameters.
type Endpoint interface {
	// Request completes with the JSON result ("null" for a null result), or fails with a ResponseErrorException.
	Request(method string, params any) CompletableFuture[json.RawMessage]
	Notify(method string, params any)
}

// messageID is the Either<String, Number> of an identifiable message.
type messageID struct {
	text     string
	isNumber bool
}

func (id *messageID) write(out *bytes.Buffer) {
	if id.isNumber {
		out.WriteString(id.text)
	} else {
		writeJSONString(out, id.text, true)
	}
}

// messageParams are params that are not null: a value of the type of the member's parameter, or JSON if the type is
// not known.
type messageParams struct {
	value   reflect.Value
	element *jsonElement
}

func (p *messageParams) write(out *bytes.Buffer) error {
	if p == nil {
		out.WriteString("null")
		return nil
	}
	if p.element != nil {
		p.element.write(out, elementStyle{html: true})
		return nil
	}
	return encodeValue(out, p.value)
}

// message is a request (id and method), a response (id only) or a notification (method only).
type message struct {
	jsonrpc string
	id      *messageID
	method  *string
	params  *messageParams
	result  *jsonElement
	err     *ResponseError
}

// String is Message.toString.
func (m *message) String() string {
	var out bytes.Buffer
	jsonrpc := m.jsonrpc
	if jsonrpc == "" {
		jsonrpc = "2.0"
	}
	out.WriteString(`{"jsonrpc":`)
	writeJSONString(&out, jsonrpc, true)
	if m.id != nil {
		out.WriteString(`,"id":`)
		m.id.write(&out)
	}
	var err error
	switch {
	case m.method != nil:
		out.WriteString(`,"method":`)
		writeJSONString(&out, *m.method, true)
		out.WriteString(`,"params":`)
		err = m.params.write(&out)
	case m.err != nil:
		out.WriteString(`,"error":`)
		err = encodeValue(&out, reflect.ValueOf(m.err))
	default:
		out.WriteString(`,"result":`)
		if m.result == nil {
			out.WriteString("null")
		} else {
			m.result.write(&out, elementStyle{html: true})
		}
	}
	if err != nil {
		return err.Error()
	}
	out.WriteByte('}')
	return prettyString(out.Bytes())
}

// parseMessage is MessageJsonHandler.parseMessage. The message is nil if the text is empty or null. An issue is the
// cause of a MessageIssueException for a message that was identified; any other failure is a panic.
func (e *localEndpoint) parseMessage(text []uint16) (m *message, issue error) {
	in := newJSONReader(text)
	gsonRead(in, func() { m, issue = e.readMessage(in) })
	if m == nil || issue != nil {
		return m, issue
	}
	defer func() {
		r := recover()
		if r == nil {
			return
		}
		t, ok := r.(*rt.Throwable)
		if !ok || t.Name != malformedJson {
			panic(r)
		}
		issue = t
	}()
	in.peek() // The reader is strict here: anything after the message is malformed.
	return m, nil
}

// readMessage is MessageTypeAdapter.read.
func (e *localEndpoint) readMessage(in *jsonReader) (m *message, issue error) {
	if in.peek() == tokenNull {
		in.nextNull()
		return nil, nil
	}
	in.beginObject()
	m = &message{}
	defer func() {
		r := recover()
		if r == nil {
			return
		}
		t, ok := r.(*rt.Throwable)
		if !ok || !hasClass(t, []string{jsonSyntax, malformedJson, eofException}) || m.id == nil && m.method == nil {
			panic(r)
		}
		issue = t
	}()
	for in.hasNext() {
		switch in.nextName() {
		case "jsonrpc":
			m.jsonrpc = in.nextString()
		case "id":
			if in.peek() == tokenNumber {
				m.id = &messageID{text: strconv.Itoa(in.nextInt()), isNumber: true}
			} else {
				m.id = &messageID{text: in.nextString()}
			}
		case "method":
			method := in.nextString()
			m.method = &method
		case "params":
			m.params = e.readParams(in, m.method)
		case "result":
			m.result = parseElement(in)
		case "error":
			m.err = nil
			fromJSON(in, reflect.ValueOf(&m.err).Elem())
		default:
			in.skipValue()
		}
	}
	if m.params != nil && m.params.element != nil && m.method != nil {
		// The method may have been read after the params.
		m.params = e.readParams(newTreeReader(m.params.element), m.method)
	}
	in.endObject()
	if m.id == nil && m.method == nil {
		throw(jsonParse, "Unable to identify the input message.")
	}
	return m, nil
}

// readParams is MessageTypeAdapter.parseParams.
func (e *localEndpoint) readParams(in *jsonReader, method *string) *messageParams {
	if in.peek() == tokenNull {
		in.nextNull()
		return nil
	}
	if method != nil {
		if parameterType := e.parameterType(*method); parameterType != nil {
			value := reflect.New(parameterType).Elem()
			if !fromJSON(in, value) || isNull(value) {
				return nil
			}
			return &messageParams{value: value}
		}
	}
	element := parseElement(in)
	if element.kind == tokenNull || method != nil && len(element.items) == 0 && len(element.members) == 0 &&
		(element.kind == tokenBeginArray || element.kind == tokenBeginObject) {
		return nil
	}
	return &messageParams{element: element}
}

// requestFuture is the future of a sent request.
type requestFuture struct {
	done     chan struct{}
	once     sync.Once
	result   json.RawMessage
	err      error
	onCancel func()
	canceled atomic.Bool
}

func (f *requestFuture) complete(result json.RawMessage, err error) bool {
	completed := false
	f.once.Do(func() {
		f.result, f.err = result, err
		close(f.done)
		completed = true
	})
	return completed
}

func (f *requestFuture) Done() <-chan struct{} { return f.done }
func (f *requestFuture) Value() (json.RawMessage, error) {
	<-f.done
	return f.result, f.err
}

// Cancel asks the other side to cancel the request, also if the future is already complete, and fails the future with a
// CancellationException.
func (f *requestFuture) Cancel(mayInterruptIfRunning bool) bool {
	f.onCancel()
	if f.complete(nil, rt.NewThrowableOf(cancellationException, "")) {
		f.canceled.Store(true)
	}
	return f.canceled.Load()
}

// remoteEndpoint sends the messages of this side and dispatches those of the other side to the local endpoint.
type remoteEndpoint struct {
	out   *messageWriter
	local *localEndpoint

	sentMu sync.Mutex
	nextID int
	sent   map[string]*requestFuture

	receivedMu sync.Mutex
	received   map[string]*receivedRequest // by the text of the id: 1 and "1" are the same
}

// receivedRequest is a request without a response. The first of its result and its cancellation is the answer.
type receivedRequest struct {
	message  *message
	answered atomic.Bool
}

func newRemoteEndpoint(out *messageWriter, local *localEndpoint) *remoteEndpoint {
	return &remoteEndpoint{out: out, local: local, sent: map[string]*requestFuture{}, received: map[string]*receivedRequest{}}
}

// messageJSON is the text of a request, or of a notification if id is nil.
func messageJSON(id *messageID, method string, params any) ([]byte, error) {
	var content bytes.Buffer
	content.WriteString(`{"jsonrpc":"2.0",`)
	if id != nil {
		content.WriteString(`"id":`)
		id.write(&content)
		content.WriteByte(',')
	}
	content.WriteString(`"method":`)
	writeJSONString(&content, method, true)
	content.WriteString(`,"params":`)
	if err := encodeValue(&content, reflect.ValueOf(params)); err != nil {
		return nil, err
	}
	content.WriteByte('}')
	return content.Bytes(), nil
}

func (e *remoteEndpoint) Request(method string, params any) CompletableFuture[json.RawMessage] {
	e.sentMu.Lock()
	e.nextID++
	id := &messageID{text: strconv.Itoa(e.nextID)}
	future := &requestFuture{
		done:     make(chan struct{}),
		onCancel: func() { e.Notify(cancelMethod, &cancelParams{id: EitherForLeft[string, lazyNumber](id.text)}) },
	}
	// Store the request before it is sent, so that the response finds it.
	e.sent[id.text] = future
	e.sentMu.Unlock()
	content, err := messageJSON(id, method, params)
	if err == nil {
		err = e.out.write(content)
	}
	if err != nil {
		// The message could not be sent, e.g. because the communication channel was closed.
		future.complete(nil, err)
	}
	return future
}

func (e *remoteEndpoint) Notify(method string, params any) {
	content, err := messageJSON(nil, method, params)
	if err == nil {
		err = e.out.write(content)
	}
	if err != nil {
		level := "WARNING"
		if indicatesStreamClosed(err) {
			level = "INFO"
		}
		logMessage(level, remoteEndpointClass+" notify", "Failed to send notification message.", err)
	}
}

// consume handles a received message.
func (e *remoteEndpoint) consume(m *message) {
	switch {
	case m == nil:
		logMessage("WARNING", remoteEndpointClass+" consume", "Unkown message type.", nil)
	case m.id != nil && m.method != nil:
		e.handleRequest(m)
	case m.id != nil:
		e.handleResponse(m)
	default:
		e.handleNotification(m)
	}
}

// handleIssue is RemoteEndpoint.handle for the only issue that parsing reports.
func (e *remoteEndpoint) handleIssue(m *message, cause error) {
	switch {
	case m.id != nil && m.method != nil:
		e.mustRespondError(m.id, &ResponseError{code: codeParseError, message: messageNotParsed, data: cause})
	case m.id != nil:
		if future := e.takeSent(m); future != nil {
			future.complete(nil, newMessageIssueException())
		} else {
			logIssue("ResponseMessage", cause)
		}
	default:
		logIssue("NotificationMessage", cause)
	}
}

func logIssue(class string, cause error) {
	logMessage("WARNING", remoteEndpointClass+" logIssues", "Issue found in "+class+": "+messageNotParsed, cause)
}

// takeSent removes the request that a response answers. It logs a response without one.
func (e *remoteEndpoint) takeSent(m *message) *requestFuture {
	e.sentMu.Lock()
	future := e.sent[m.id.text]
	delete(e.sent, m.id.text)
	e.sentMu.Unlock()
	if future == nil {
		logMessage("WARNING", remoteEndpointClass+" handleResponse", "Unmatched response message: "+m.String(), nil)
	}
	return future
}

func (e *remoteEndpoint) handleResponse(m *message) {
	future := e.takeSent(m)
	switch {
	case future == nil:
	case m.err != nil:
		future.complete(nil, newResponseErrorException(m.err))
	case m.result == nil:
		future.complete(nullJSON, nil)
	default:
		future.complete(json.RawMessage(m.result.String()), nil)
	}
}

type cancelParams struct {
	id *Either[string, lazyNumber]
}

func (p *cancelParams) idText() string {
	if p.id == nil {
		return "null"
	}
	return plainString(p.id.jsonDelegate())
}

func (e *remoteEndpoint) handleNotification(m *message) {
	if *m.method == cancelMethod && e.handleCancellation(m) {
		return
	}
	if err := e.local.notify(*m.method, m.params); err != nil {
		logMessage("WARNING", remoteEndpointClass+" handleNotification", "Notification threw an exception: "+m.String(), err)
	}
}

func (e *remoteEndpoint) handleCancellation(m *message) bool {
	source := remoteEndpointClass + " handleCancellation"
	if m.params == nil {
		logMessage("WARNING", source, "Missing 'params' attribute of cancel notification.", nil)
		return false
	}
	params, ok := m.params.value.Interface().(*cancelParams)
	if !ok {
		logMessage("WARNING", source, "Cancellation support is disabled, since the '"+cancelMethod+"' method has been registered explicitly.", nil)
		return false
	}
	id := params.idText()
	e.receivedMu.Lock()
	request := e.received[id]
	e.receivedMu.Unlock()
	if request == nil {
		logMessage("WARNING", source, "Unmatched cancel notification for request id "+id, nil)
		return true
	}
	// Cancelling does not stop the computation, as with a CompletableFuture; its result is dropped.
	e.answer(request, reflect.Value{}, rt.NewThrowableOf(cancellationException, ""))
	return true
}

func (e *remoteEndpoint) handleRequest(m *message) {
	future, err := e.local.request(*m.method, m.params)
	if err != nil {
		e.mustRespondError(m.id, exceptionError(err))
		return
	}
	if future == nil {
		// A notification method was called as a request. LSP4J logs this exception and does not answer.
		throw(nullPointer, "")
	}
	request := &receivedRequest{message: m}
	e.receivedMu.Lock()
	e.received[m.id.text] = request
	e.receivedMu.Unlock()
	complete := func() {
		result, err := future.value()
		e.answer(request, result, err)
	}
	select {
	case <-future.done:
		complete()
	default:
		go func() {
			<-future.done
			complete()
		}()
	}
}

// answer writes the response of a request. A result that cannot be written is answered with an error.
func (e *remoteEndpoint) answer(request *receivedRequest, result reflect.Value, failure error) {
	if !request.answered.CompareAndSwap(false, true) {
		return
	}
	m := request.message
	if failure == nil {
		failure = e.respond(m.id, result)
	}
	if failure != nil {
		if err := e.respondError(m.id, failureError(m, failure)); err != nil {
			return // LSP4J loses this exception and keeps the request in its map
		}
	}
	e.receivedMu.Lock()
	delete(e.received, m.id.text)
	e.receivedMu.Unlock()
}

// failureError is the error for a future that failed.
func failureError(m *message, failure error) *ResponseError {
	cause := failure
	for isClass(cause, completionException) && causeOf(cause) != nil {
		cause = causeOf(cause)
	}
	if isClass(cause, cancellationException) {
		return &ResponseError{
			code:    codeRequestCancelled,
			message: "The request (id: " + m.id.text + ", method: '" + *m.method + "') has been cancelled",
		}
	}
	if !isClass(failure, completionException) {
		failure = causedBy(completionException, failure)
	}
	return exceptionError(failure)
}

// isClass reports whether err is an exception of the class, by the text of Throwable.toString.
func isClass(err error, class string) bool {
	text := err.Error()
	return text == class || strings.HasPrefix(text, class+": ")
}

func (e *remoteEndpoint) respond(id *messageID, result reflect.Value) error {
	var encoded bytes.Buffer
	if err := encodeValue(&encoded, result); err != nil {
		return err
	}
	return e.writeResponse(id, "result", encoded.Bytes())
}

func (e *remoteEndpoint) respondError(id *messageID, responseError *ResponseError) error {
	encoded, err := encodeJSON(responseError)
	if err != nil {
		return err
	}
	return e.writeResponse(id, "error", encoded)
}

// mustRespondError is used on the listening goroutine, which logs the failure.
func (e *remoteEndpoint) mustRespondError(id *messageID, responseError *ResponseError) {
	if err := e.respondError(id, responseError); err != nil {
		panic(err)
	}
}

func (e *remoteEndpoint) writeResponse(id *messageID, member string, value []byte) error {
	var content bytes.Buffer
	content.WriteString(`{"jsonrpc":"2.0","id":`)
	id.write(&content)
	content.WriteString(`,"` + member + `":`)
	content.Write(value)
	content.WriteByte('}')
	return e.out.write(content.Bytes())
}

// exceptionError is RemoteEndpoint.DEFAULT_EXCEPTION_HANDLER.
func exceptionError(err error) *ResponseError {
	if response, ok := err.(*ResponseErrorException); ok {
		return response.responseError
	}
	if isClass(err, completionException) || isClass(err, invocationTarget) {
		if response, ok := causeOf(err).(*ResponseErrorException); ok {
			return response.responseError
		}
	}
	text := messageOf(err)
	if text == "" {
		text = "null"
	}
	logMessage("SEVERE", remoteEndpointClass+" fallbackResponseError", "Internal error: "+text, err)
	var stackTrace strings.Builder
	rt.PrintStackTrace(&stackTrace, err)
	return &ResponseError{code: codeInternalError, message: "Internal error.", data: stackTrace.String()}
}

// ioException is the Java exception for a failed read or write.
func ioException(err error) *rt.Throwable {
	switch {
	case errors.Is(err, net.ErrClosed):
		return rt.NewThrowableOf(socketException, "Socket closed")
	case errors.Is(err, syscall.ECONNRESET):
		return rt.NewThrowableOf(socketException, "Connection reset")
	case errors.Is(err, syscall.EPIPE):
		return rt.NewThrowableOf(socketException, "Broken pipe (Write failed)")
	case errors.Is(err, os.ErrDeadlineExceeded):
		return rt.NewThrowableOf(socketTimeout, "Read timed out")
	case errors.Is(err, io.ErrClosedPipe):
		return rt.NewThrowableOf(ioExceptionClass, "Pipe closed")
	case errors.Is(err, os.ErrClosed):
		return rt.NewThrowableOf(ioExceptionClass, "Stream closed")
	}
	return rt.NewThrowableOf(ioExceptionClass, err.Error())
}

// indicatesStreamClosed is JsonRpcException.indicatesStreamClosed.
func indicatesStreamClosed(err error) bool {
	e, ok := err.(*rt.Throwable)
	if !ok {
		return false
	}
	switch e.Name {
	case jsonRpcException:
		return indicatesStreamClosed(e.Cause)
	case socketTimeout:
		return true
	case socketException:
		return e.Msg == "Connection reset" || e.Msg == "Socket closed" || e.Msg == "Broken pipe (Write failed)"
	case ioExceptionClass:
		return e.Msg == "Stream closed" || e.Msg == "Pipe closed"
	}
	return false
}

// localEndpoint invokes the members of the local service (ServiceEndpoints.toEndpoint).
type localEndpoint struct {
	handlers map[string]reflect.Value // an invalid value is a method that throws UnsupportedOperationException
}

func newLocalEndpoint(service any) *localEndpoint {
	e := &localEndpoint{handlers: map[string]reflect.Value{}}
	if server, ok := service.(LanguageServer); ok {
		e.register(server, languageServerMethods)
		e.register(server.GetTextDocumentService(), textDocumentMethods)
		e.register(server.GetWorkspaceService(), workspaceMethods)
	}
	if annotated, ok := service.(interface{ JsonRequests() map[string]string }); ok {
		e.register(service, annotated.JsonRequests())
	}
	if annotated, ok := service.(interface{ JsonNotifications() map[string]string }); ok {
		e.register(service, annotated.JsonNotifications())
	}
	return e
}

func (e *localEndpoint) register(service any, methods map[string]string) {
	for method, member := range methods {
		if _, ok := e.handlers[method]; ok {
			panic(rt.NewIllegalStateException("Duplicate RPC method " + method + "."))
		}
		var handler reflect.Value
		switch member {
		case "":
		case noOperation:
			handler = reflect.ValueOf(func(json.RawMessage) {})
		default:
			handler = reflect.ValueOf(service).MethodByName(member)
			if !handler.IsValid() || handler.Type().NumIn() > 1 {
				panic(rt.NewIllegalStateException(fmt.Sprintf("%T has no member %s with at most one parameter for %s", service, member, method)))
			}
		}
		e.handlers[method] = handler
	}
}

// localFuture is the future that a member returned. A nil *localFuture is the null result of a void member.
type localFuture struct {
	done  <-chan struct{}
	value func() (reflect.Value, error)
}

// parameterType is the type of the only parameter of a method, or nil.
func (e *localEndpoint) parameterType(method string) reflect.Type {
	handler, ok := e.handlers[method]
	if !ok && method == cancelMethod {
		return reflect.TypeFor[*cancelParams]()
	}
	if !handler.IsValid() || handler.Type().NumIn() != 1 {
		return nil
	}
	return handler.Type().In(0)
}

// request is GenericEndpoint.request. The future is nil if the member returned none.
func (e *localEndpoint) request(method string, params *messageParams) (*localFuture, error) {
	if handler, ok := e.handlers[method]; ok {
		return invoke(handler, method, params)
	}
	message, source := "Unsupported request method: "+method, genericEndpointClass+" request"
	if isOptionalMethod(method) {
		logMessage("INFO", source, message, nil)
		return completedFuture(nil), nil
	}
	logMessage("WARNING", source, message, nil)
	return completedFuture(newResponseErrorException(&ResponseError{code: codeMethodNotFound, message: message})), nil
}

// notify is GenericEndpoint.notify.
func (e *localEndpoint) notify(method string, params *messageParams) error {
	if handler, ok := e.handlers[method]; ok {
		_, err := invoke(handler, method, params)
		return err
	}
	level := "WARNING"
	if isOptionalMethod(method) {
		level = "INFO"
	}
	logMessage(level, genericEndpointClass+" notify", "Unsupported notification method: "+method, nil)
	return nil
}

func isOptionalMethod(method string) bool { return strings.HasPrefix(method, "$/") }

// completedFuture is a future with a null result, or one that failed.
func completedFuture(failure error) *localFuture {
	done := make(chan struct{})
	close(done)
	return &localFuture{done: done, value: func() (reflect.Value, error) { return reflect.Value{}, failure }}
}

// invoke calls a member. A panic of the member is returned as Java reports it: in an InvocationTargetException in a
// RuntimeException.
func invoke(handler reflect.Value, method string, params *messageParams) (future *localFuture, err error) {
	defer func() {
		if r := recover(); r != nil {
			target := rt.NewThrowableOf(invocationTarget, "")
			target.Cause = rt.AsError(r)
			future, err = nil, causedBy("java.lang.RuntimeException", target)
		}
	}()
	if !handler.IsValid() {
		panic(newUnsupportedOperationException())
	}
	var arguments []reflect.Value
	if handler.Type().NumIn() == 1 {
		argument := reflect.Zero(handler.Type().In(0))
		if params != nil {
			argument = params.value
		}
		arguments = append(arguments, argument)
	} else if params != nil {
		logMessage("WARNING", genericEndpointClass+" getArguments",
			fmt.Sprintf("Unexpected params '%s' for '%s' is ignored", params.element, methodText(method)), nil)
	}
	results := handler.Call(arguments)
	if len(results) == 0 {
		return nil, nil
	}
	return newLocalFuture(results[0].Interface())
}

// methodText is Method.toString for the standard methods without parameters, and otherwise the JSON-RPC method.
func methodText(method string) string {
	switch method {
	case "shutdown":
		return "public abstract java.util.concurrent.CompletableFuture org.eclipse.lsp4j.services.LanguageServer.shutdown()"
	case "exit":
		return "public abstract void org.eclipse.lsp4j.services.LanguageServer.exit()"
	}
	return method
}

// newLocalFuture accepts a future with Value() (T, error), or one with Failure() any, whose value is Scala's Unit.
func newLocalFuture(result any) (*localFuture, error) {
	if result == nil {
		return nil, nil
	}
	future, ok := result.(interface{ Done() <-chan struct{} })
	if !ok {
		return nil, rt.NewIllegalStateException(fmt.Sprintf("%T is not a future", result))
	}
	if unit, ok := result.(interface{ Failure() any }); ok {
		return &localFuture{done: future.Done(), value: func() (reflect.Value, error) {
			if failure := unit.Failure(); failure != nil {
				return reflect.Value{}, rt.AsError(failure)
			}
			// Gson writes the BoxedUnit object without members.
			return reflect.ValueOf(struct{}{}), nil
		}}, nil
	}
	value := reflect.ValueOf(result).MethodByName("Value")
	if !value.IsValid() || value.Type().NumIn() != 0 || value.Type().NumOut() != 2 {
		return nil, rt.NewIllegalStateException(fmt.Sprintf("%T is not a future", result))
	}
	return &localFuture{done: future.Done(), value: func() (reflect.Value, error) {
		results := value.Call(nil)
		err, _ := results[1].Interface().(error)
		return results[0], err
	}}, nil
}
