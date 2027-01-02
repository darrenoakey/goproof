// Launcher and message streams of org.eclipse.lsp4j.jsonrpc. The API is documented in API.md.
//
// Source: deps lsp4j (library stand-in, not a Viper source file)

package lsp4j

import (
	"bufio"
	"io"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"unicode/utf16"

	"gobra-direct/viper/rt"
)

// ExecutorService runs the listening task.
type ExecutorService interface{ Execute(runnable func()) }

// Launcher connects a local service with a remote proxy of type T.
type Launcher[T any] interface {
	// StartListening reads messages on the executor service until the input ends.
	StartListening() *Listening
	GetRemoteProxy() T
}

// Listening is the Future<Void> of StartListening.
type Listening struct {
	done    chan struct{}
	failure error
}

// Get blocks until the input has ended. It panics with an ExecutionException if the launcher was already listening.
func (l *Listening) Get() {
	<-l.done
	if l.failure != nil {
		panic(causedBy("java.util.concurrent.ExecutionException", l.failure))
	}
}

// Builder is Launcher.Builder.
type Builder[T any] struct {
	localService    any
	remoteInterface func(Endpoint) T
	input           io.Reader
	output          io.Writer
	executorService ExecutorService
}

func NewBuilder[T any]() *Builder[T] { return &Builder[T]{} }

// SetLocalService sets the object that receives the messages. Besides the standard methods of a LanguageServer it
// serves those listed by its methods JsonRequests and JsonNotifications (JSON-RPC method -> Go member).
func (b *Builder[T]) SetLocalService(localService any) *Builder[T] {
	b.localService = localService
	return b
}

// SetRemoteInterface sets the constructor of the remote proxy. Java creates the proxy from the interface class.
func (b *Builder[T]) SetRemoteInterface(remoteInterface func(Endpoint) T) *Builder[T] {
	b.remoteInterface = remoteInterface
	return b
}

func (b *Builder[T]) SetInput(input io.Reader) *Builder[T] {
	b.input = input
	return b
}

func (b *Builder[T]) SetOutput(output io.Writer) *Builder[T] {
	b.output = output
	return b
}

func (b *Builder[T]) SetExecutorService(executorService ExecutorService) *Builder[T] {
	b.executorService = executorService
	return b
}

func (b *Builder[T]) Create() Launcher[T] {
	if b.input == nil {
		panic(rt.NewIllegalStateException("Input stream must be configured."))
	}
	if b.output == nil {
		panic(rt.NewIllegalStateException("Output stream must be configured."))
	}
	if b.localService == nil {
		panic(rt.NewIllegalStateException("Local service must be configured."))
	}
	if b.remoteInterface == nil {
		panic(rt.NewIllegalStateException("Remote interface must be configured."))
	}
	endpoint := newRemoteEndpoint(&messageWriter{out: b.output}, newLocalEndpoint(b.localService))
	return &standardLauncher[T]{
		input:           bufio.NewReader(b.input),
		endpoint:        endpoint,
		remoteProxy:     b.remoteInterface(endpoint),
		executorService: b.executorService,
	}
}

type standardLauncher[T any] struct {
	input           *bufio.Reader
	endpoint        *remoteEndpoint
	remoteProxy     T
	executorService ExecutorService
	running         atomic.Bool
}

func (l *standardLauncher[T]) GetRemoteProxy() T { return l.remoteProxy }

func (l *standardLauncher[T]) StartListening() *Listening {
	listening := &Listening{done: make(chan struct{})}
	task := func() {
		defer close(listening.done)
		if !l.running.CompareAndSwap(false, true) {
			listening.failure = rt.NewIllegalStateException("The message processor is already running.")
			return
		}
		defer l.running.Store(false)
		if err := listen(l.input, l.endpoint); err != nil {
			logMessage("SEVERE", "org.eclipse.lsp4j.jsonrpc.json.ConcurrentMessageProcessor run", err.GetMessage(), err)
		}
	}
	if l.executorService == nil {
		go task()
	} else {
		l.executorService.Execute(task)
	}
	return listening
}

// messageWriter is StreamMessageConsumer: it writes one message at a time.
type messageWriter struct {
	mu  sync.Mutex
	out io.Writer
}

// write fails with a JsonRpcException.
func (w *messageWriter) write(content []byte) error {
	framed := append([]byte("Content-Length: "+strconv.Itoa(len(content))+"\r\n\r\n"), content...)
	w.mu.Lock()
	defer w.mu.Unlock()
	_, err := w.out.Write(framed)
	if flusher, ok := w.out.(interface{ Flush() error }); ok && err == nil {
		err = flusher.Flush()
	}
	if err != nil {
		return causedBy(jsonRpcException, ioException(err))
	}
	return nil
}

const messageProducerClass = "org.eclipse.lsp4j.jsonrpc.json.StreamMessageProducer"

// fireError logs an exception that does not end the listening.
func fireError(err error) {
	message := messageOf(err)
	if message == "" {
		message = "An error occurred while processing an incoming message."
	}
	logMessage("SEVERE", messageProducerClass+" fireError", message, err)
}

type messageHeaders struct {
	contentLength int
	charset       string
}

func newMessageHeaders() messageHeaders { return messageHeaders{contentLength: -1, charset: "UTF-8"} }

// parse reads one header line. Unknown headers are ignored.
func (h *messageHeaders) parse(line string) {
	key, value, ok := strings.Cut(line, ":")
	if !ok {
		return
	}
	switch javaTrim(key) {
	case "Content-Length":
		text := javaTrim(value)
		length, err := strconv.ParseInt(text, 10, 32)
		if err != nil {
			fireError(rt.NewThrowableOf(numberFormat, "For input string: \""+text+"\""))
			return
		}
		h.contentLength = int(length)
	case "Content-Type":
		if _, charset, ok := strings.Cut(line, "charset="); ok {
			h.charset = javaTrim(charset)
		}
	}
}

// listen is StreamMessageProducer.listen. It returns nil at the end of the input, also inside a message, and when the
// stream was closed.
func listen(input *bufio.Reader, endpoint *remoteEndpoint) *rt.Throwable {
	var header, debug []rune // the bytes of the input as characters
	newLine := false
	headers := newMessageHeaders()
	for {
		c, err := input.ReadByte()
		if err == io.EOF {
			return nil
		}
		if err != nil {
			exception := ioException(err)
			if indicatesStreamClosed(exception) {
				logMessage("INFO", messageProducerClass+" fireStreamClosed", exception.Msg, exception)
				return nil
			}
			return causedBy(jsonRpcException, exception)
		}
		debug = append(debug, rune(c))
		switch c {
		case '\n':
			if newLine {
				// Two consecutive newlines signal the start of the message content.
				if headers.contentLength < 0 {
					fireError(rt.NewIllegalStateException("Missing header Content-Length in input \"" + string(debug) + "\""))
				} else if !handleMessage(input, headers, endpoint) {
					return nil
				}
				headers = newMessageHeaders()
				debug = nil
			} else if header != nil {
				headers.parse(string(header))
				header = nil
			}
			newLine = true
		case '\r':
		default:
			header = append(header, rune(c))
			newLine = false
		}
	}
}

// handleMessage reads and handles the content of a message. It reports false at the end of the input. Every exception
// is logged, in order to keep the listening goroutine alive.
func handleMessage(input *bufio.Reader, headers messageHeaders, endpoint *remoteEndpoint) (proceed bool) {
	defer func() {
		if r := recover(); r != nil {
			fireError(rt.AsError(r))
			proceed = true
		}
	}()
	content := make([]byte, headers.contentLength)
	if _, err := io.ReadFull(input, content); err == io.EOF || err == io.ErrUnexpectedEOF {
		return false
	} else if err != nil {
		panic(ioException(err))
	}
	m, issue := endpoint.local.parseMessage(decodeCharset(content, headers.charset))
	if issue != nil {
		endpoint.handleIssue(m, issue)
	} else {
		endpoint.consume(m)
	}
	return true
}

// decodeCharset is new String(content, charset) for the charsets that every Java platform has.
func decodeCharset(content []byte, charset string) []uint16 {
	name := strings.ToUpper(charset)
	switch name {
	case "UTF-8", "UTF8":
		return jsonText(content)
	case "US-ASCII", "ASCII", "ISO-8859-1", "ISO8859_1", "LATIN1":
		text := make([]uint16, len(content))
		for i, c := range content {
			text[i] = uint16(c)
			if c >= 0x80 && strings.HasSuffix(name, "ASCII") {
				text[i] = 0xfffd
			}
		}
		return text
	case "UTF-16", "UTF-16BE", "UTF-16LE":
		little := name == "UTF-16LE"
		if name == "UTF-16" && len(content) >= 2 {
			if content[0] == 0xff && content[1] == 0xfe {
				little, content = true, content[2:]
			} else if content[0] == 0xfe && content[1] == 0xff {
				content = content[2:]
			}
		}
		text := make([]uint16, 0, len(content)/2+1)
		for ; len(content) >= 2; content = content[2:] {
			if little {
				text = append(text, uint16(content[1])<<8|uint16(content[0]))
			} else {
				text = append(text, uint16(content[0])<<8|uint16(content[1]))
			}
		}
		if len(content) == 1 {
			text = append(text, 0xfffd)
		}
		return utf16.Encode(utf16.Decode(text)) // an unpaired surrogate is replaced
	}
	throw("java.io.UnsupportedEncodingException", charset)
	return nil
}
