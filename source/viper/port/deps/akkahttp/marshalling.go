// Source: deps akkahttp (library stand-in, not a Viper source file)

package akkahttp

import (
	"gobra-direct/viper/rt"
)

const applicationJson = "application/json"

// HttpResponse has either a strict entity (body) or a chunked one (stream).
type HttpResponse struct {
	status      int
	allow       string // the Allow header; empty if absent
	contentType string
	body        []byte
	// stream passes the chunks to emit and returns the failure of the stream, if any.
	stream func(emit func(ByteString)) error
}

// Marshaller is ToResponseMarshaller[T] for responses of type application/json.
type Marshaller[T any] struct {
	marshal func(T) *HttpResponse
}

// SprayJsonMarshaller is the marshaller that SprayJsonSupport derives from a RootJsonWriter[T].
func SprayJsonMarshaller[T any](write func(T) ([]byte, error)) Marshaller[T] {
	return Marshaller[T]{func(value T) *HttpResponse {
		body, err := write(value)
		if err != nil {
			panic(err)
		}
		return &HttpResponse{status: 200, contentType: applicationJson, body: body}
	}}
}

// EntitySource is the part of Source[E, _] that is needed to stream its elements.
type EntitySource[E any] interface {
	// Run passes all elements to emit on the calling goroutine. If emit panics,
	// Run cancels the source and returns the panic value as error.
	Run(emit func(E)) error
}

// SprayJsonSourceMarshaller is the marshaller for Source[E, _] given a RootJsonWriter[E] and an
// implicit EntityStreamingSupport: each element becomes one chunk framed by support.
func SprayJsonSourceMarshaller[S EntitySource[E], E any](write func(E) ([]byte, error), support *JsonEntityStreamingSupport) Marshaller[S] {
	return Marshaller[S]{func(source S) *HttpResponse {
		return &HttpResponse{status: 200, contentType: applicationJson, stream: func(emit func(ByteString)) error {
			framing := support.framingRenderer.attach(emit)
			err := source.Run(func(element E) {
				rendered, err := write(element)
				if err != nil {
					panic(err)
				}
				framing.push(ByteString(rendered))
			})
			if err != nil {
				return err
			}
			framing.complete()
			return nil
		}}
	}}
}

// ToResponseMarshallable is a value together with its marshaller.
type ToResponseMarshallable struct {
	marshal func() *HttpResponse
}

// NewToResponseMarshallable is the implicit conversion of a value that has a ToResponseMarshaller.
func NewToResponseMarshallable[T any](value T, marshaller Marshaller[T]) ToResponseMarshallable {
	return ToResponseMarshallable{func() *HttpResponse { return marshaller.marshal(value) }}
}

// respond marshals the value before it negotiates the content type; a rejected stream is not run.
func (m ToResponseMarshallable) respond(ctx *RequestContext) RouteResult {
	response := m.marshal()
	if !ctx.acceptsJson {
		return reject(unacceptedResponseContentTypeRejection{supported: applicationJson})
	}
	return RouteResult{response: response}
}

// --- Entity streaming ---

// ByteString is akka.util.ByteString, an immutable sequence of bytes.
type ByteString string

// NewByteString is ByteString(s), the UTF-8 encoding of s.
func NewByteString(s string) ByteString { return ByteString(s) }

// Flow is akka.stream.scaladsl.Flow[In, Out, _]: a stage that can be attached to many streams.
type Flow[In, Out any] struct {
	attach func(emit func(Out)) flowInput[In]
}

// flowInput is the input side of an attached flow.
type flowInput[In any] struct {
	push     func(In)
	complete func()
}

// NewFlow is Flow[T], which passes on all elements.
func NewFlow[T any]() *Flow[T, T] {
	return &Flow[T, T]{func(emit func(T)) flowInput[T] {
		return flowInput[T]{push: emit, complete: func() {}}
	}}
}

// Intersperse emits start before the first element, inject between two elements, and end on
// completion. An empty stream results in start and end.
func (f *Flow[In, Out]) Intersperse(start, inject, end Out) *Flow[In, Out] {
	return &Flow[In, Out]{func(emit func(Out)) flowInput[In] {
		started := false
		input := f.attach(func(x Out) {
			if started {
				emit(inject)
			} else {
				started = true
				emit(start)
			}
			emit(x)
		})
		return flowInput[In]{push: input.push, complete: func() {
			input.complete()
			if !started {
				emit(start)
			}
			emit(end)
		}}
	}}
}

// AsJava is flow.asJava. There is only one DSL here, so the flow is its own Java view.
func (f *Flow[In, Out]) AsJava() *Flow[In, Out] { return f }

// EntityStreamingSupportT is the type of the EntityStreamingSupport object.
type EntityStreamingSupportT struct{ _ byte }

var EntityStreamingSupport = &EntityStreamingSupportT{}

// JsonEntityStreamingSupport determines how streamed JSON values are framed.
type JsonEntityStreamingSupport struct {
	framingRenderer *Flow[ByteString, ByteString]
}

// Json is EntityStreamingSupport.json(), which renders the elements as a compact JSON array.
func (*EntityStreamingSupportT) Json() *JsonEntityStreamingSupport {
	return &JsonEntityStreamingSupport{NewFlow[ByteString]().Intersperse("[", ",", "]")}
}

// WithFramingRendererFlow returns a support that uses framingRenderer instead.
func (*JsonEntityStreamingSupport) WithFramingRendererFlow(framingRenderer *Flow[ByteString, ByteString]) *JsonEntityStreamingSupport {
	return &JsonEntityStreamingSupport{framingRenderer}
}

// throwableMessage is Throwable.getMessage.
func throwableMessage(err error) string {
	if t, ok := err.(interface{ GetMessage() string }); ok {
		return t.GetMessage()
	}
	return rt.Str(err)
}
