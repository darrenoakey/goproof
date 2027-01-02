// Source: Silver src/main/scala/viper/silver/utility/ProgramSubmitter.scala

package silver

import (
	"compress/gzip"
	"compress/zlib"
	"context"
	"fmt"
	"io"
	"net"
	"net/http"
	"strconv"
	"strings"
	"time"
	"unicode"
	"unicode/utf8"

	"gobra-direct/viper/rt"
)

// ProgramSubmitter is the trait for an object that submits a program to the viper-data-collection API.
type ProgramSubmitter interface {
	Is_ProgramSubmitter()
	// API_HOST is the protocol, IP address and port of server hosting the viper-data-collection API.
	API_HOST() string
	// AllowSubmission says whether program will be submitted to database.
	AllowSubmission() bool
	// Program is the plaintext Viper program that was verified.
	Program() string
	// OriginalFrontend is the frontend that generated program; if manually submitted to Silicon and Carbon this should be equal to OriginalVerifier.
	OriginalFrontend() string
	// Args are the arguments passed to the verifier.
	Args() []string
	// OriginalVerifier is the verifier used to verify program.
	OriginalVerifier() string
	// Succeeded says whether verification was successful.
	Succeeded() bool
	// Runtime is the time between verification start and end.
	Runtime() int64
	// Submit sends program and metadata to the viper-data-collection API.
	Submit()
	ProgramToString(p *Program) string
	// DidVerSucceed is the protected def didVerSucceed.
	DidVerSucceed(vr rt.Option[VerificationResult]) bool
}

// ProgramSubmitterBase holds the concrete members of the trait ProgramSubmitter.
type ProgramSubmitterBase struct {
	rt.SelfHolder
}

func (*ProgramSubmitterBase) Is_ProgramSubmitter() {}

// API_HOST is the val API_HOST = "http://viper-server.inf.ethz.ch:10000".
func (*ProgramSubmitterBase) API_HOST() string { return "http://viper-server.inf.ethz.ch:10000" }

// submitObj is the object sent by submit, rendered as ujson 1.0.0 does: fields in insertion order, no spaces, and only
// '"', '\\' and characters below ' ' escaped. A Long becomes a JSON string (JsonableLong), hence the string runtime.
type submitObj struct{ strings.Builder }

func (o *submitObj) str(s string) {
	o.WriteByte('"')
	for _, c := range s {
		switch c {
		case '"':
			o.WriteString(`\"`)
		case '\\':
			o.WriteString(`\\`)
		case '\b':
			o.WriteString(`\b`)
		case '\f':
			o.WriteString(`\f`)
		case '\n':
			o.WriteString(`\n`)
		case '\r':
			o.WriteString(`\r`)
		case '\t':
			o.WriteString(`\t`)
		default:
			if c < ' ' {
				fmt.Fprintf(o, `\u%04x`, c)
			} else {
				o.WriteRune(c)
			}
		}
	}
	o.WriteByte('"')
}

// Submit is ProgramSubmitter.submit(): sends program and metadata to the viper-data-collection API.
func (b *ProgramSubmitterBase) Submit() {
	self := b.Self().(ProgramSubmitter)
	if self.API_HOST() != "" && self.AllowSubmission() {
		submission := &submitObj{}
		submission.WriteString(`{"program":`)
		submission.str(self.Program())
		submission.WriteString(`,"frontend":`)
		submission.str(self.OriginalFrontend())
		submission.WriteString(`,"args":[`)
		for i, a := range self.Args() {
			if i > 0 {
				submission.WriteByte(',')
			}
			submission.str(a)
		}
		submission.WriteString(`],"originalVerifier":`)
		submission.str(self.OriginalVerifier())
		submission.WriteString(`,"success":` + strconv.FormatBool(self.Succeeded()))
		submission.WriteString(`,"runtime":"` + strconv.FormatInt(self.Runtime(), 10) + `"}`)

		if err := submitPost(self.API_HOST()+"/submit-program", submission.String()); err != nil {
			fmt.Println("Program couldn't be submitted")
		}
	}
}

// submitTimeout is readTimeout and connectTimeout of the package-level session of requests 0.3.0, in milliseconds
// there. That session keeps no cookies and uses no proxy.
const submitTimeout = 10 * 1000 * time.Millisecond

// submitConn applies the read timeout to every single read, as java.net.Socket does.
type submitConn struct{ net.Conn }

func (c submitConn) Read(p []byte) (int, error) {
	if err := c.SetReadDeadline(time.Now().Add(submitTimeout)); err != nil {
		return 0, err
	}
	return c.Conn.Read(p)
}

var submitTransport = &http.Transport{
	DialContext: func(ctx context.Context, network, address string) (net.Conn, error) {
		c, err := (&net.Dialer{Timeout: submitTimeout}).DialContext(ctx, network, address)
		if err != nil {
			return nil, err
		}
		return submitConn{c}, nil
	},
	DisableCompression: true, // Accept-Encoding is set, and the response decompressed, by submitPost
}

// submitPost is requests.post(url, data = body) of requests 0.3.0. That version does not check the status code: only a
// failed exchange is an error. The body is sent chunked and as application/octet-stream, because the request blob of a
// geny.Writable has neither a length nor a type of its own. Up to five redirects are followed with the same method and body.
func submitPost(target string, body string) error {
	for maxRedirects := 5; ; maxRedirects-- {
		req, err := http.NewRequest(http.MethodPost, target, io.NopCloser(strings.NewReader(body)))
		if err != nil {
			return err
		}
		req.ContentLength = -1
		req.Header.Set("Content-Type", "application/octet-stream")
		req.Header.Set("User-Agent", "requests-scala")
		req.Header.Set("Accept-Encoding", "gzip, deflate")
		req.Header.Set("Connection", "keep-alive")
		req.Header.Set("Accept", "*/*")
		resp, err := submitTransport.RoundTrip(req)
		if err != nil {
			return err
		}
		if resp.StatusCode/100 == 3 && maxRedirects > 0 {
			_, err := io.Copy(io.Discard, resp.Body)
			_ = resp.Body.Close()
			if err != nil {
				return err
			}
			if resp.Header.Get("Location") == "" {
				return rt.NewNoSuchElementException("key not found: location")
			}
			next, err := resp.Location()
			if err != nil {
				return err
			}
			target = next.String()
			continue
		}
		defer resp.Body.Close()
		var content io.Reader = resp.Body
		switch encoding := strings.Join(resp.Header.Values("Content-Encoding"), ","); {
		case strings.Contains(encoding, "gzip"):
			if content, err = gzip.NewReader(resp.Body); err != nil {
				return err
			}
		case strings.Contains(encoding, "deflate"):
			if content, err = zlib.NewReader(resp.Body); err != nil {
				return err
			}
		}
		_, err = io.Copy(io.Discard, content)
		return err
	}
}

// ProgramToString is ProgramSubmitter.programToString(p) = FastPrettyPrinter.pretty(p).
func (*ProgramSubmitterBase) ProgramToString(p *Program) string {
	return FastPrettyPrinter.Pretty2(p)
}

// DidVerSucceed is the protected def didVerSucceed(vr).
func (*ProgramSubmitterBase) DidVerSucceed(vr rt.Option[VerificationResult]) bool {
	if res, ok := vr.Unpack(); ok {
		if _, ok := res.(*SuccessT); ok {
			return true
		}
		return false
	}
	return false
}

// ManualProgramSubmitter is to be used when no SilFrontend is available.
// Methods to call before calling submit: setProgram and setSuccess.
type ManualProgramSubmitter struct {
	ProgramSubmitterBase
	allowSubmission  bool
	program          string
	originalFrontend string
	originalVerifier string
	args             []string

	startTime int64
	succeeded bool
}

func NewManualProgramSubmitter(allowSubmission bool, program string, originalFrontend string, originalVerifier string, args []string) *ManualProgramSubmitter {
	x := &ManualProgramSubmitter{
		allowSubmission:  allowSubmission,
		program:          program,
		originalFrontend: originalFrontend,
		originalVerifier: originalVerifier,
		args:             args,
		startTime:        time.Now().UnixMilli(),
		succeeded:        false,
	}
	x.InitSelf(x)
	return x
}

func (x *ManualProgramSubmitter) AllowSubmission() bool { return x.allowSubmission }
func (x *ManualProgramSubmitter) Program() string       { return x.program }
func (x *ManualProgramSubmitter) OriginalFrontend() string {
	return x.originalFrontend
}
func (x *ManualProgramSubmitter) OriginalVerifier() string  { return x.originalVerifier }
func (x *ManualProgramSubmitter) Args() []string            { return x.args }
func (x *ManualProgramSubmitter) SetAllowSubmission(b bool) { x.allowSubmission = b }
func (x *ManualProgramSubmitter) SetProgram(p string)       { x.program = p }
func (x *ManualProgramSubmitter) SetProgram2(p *Program)    { x.program = x.ProgramToString(p) }
func (x *ManualProgramSubmitter) SetOriginalFrontend(v string) {
	x.originalFrontend = v
}
func (x *ManualProgramSubmitter) SetOriginalVerifier(v string) {
	x.originalVerifier = v
}
func (x *ManualProgramSubmitter) SetArgs(v []string)      { x.args = v }
func (x *ManualProgramSubmitter) SetSuccess(success bool) { x.succeeded = success }
func (x *ManualProgramSubmitter) Succeeded() bool         { return x.succeeded }
func (x *ManualProgramSubmitter) Runtime() int64 {
	return time.Now().UnixMilli() - x.startTime
}

// FEProgramSubmitter is a ProgramSubmitter that takes a SilFrontend to read out verification metrics,
// so they don't have to be manually defined. Assumes submit will be called after verification is finished.
type FEProgramSubmitter interface {
	ProgramSubmitter
	Is_FEProgramSubmitter()
	SetArgs(arguments []string)
}

// FEProgramSubmitterBase holds the default members of the trait FEProgramSubmitter.
type FEProgramSubmitterBase struct {
	ProgramSubmitterBase
	args     []string
	frontend SilFrontend
}

func (*FEProgramSubmitterBase) Is_FEProgramSubmitter() {}

// Args is the var args: Array[String] = Array().
func (b *FEProgramSubmitterBase) Args() []string { return b.args }

// AllowSubmission is override def allowSubmission: Boolean = frontend.config.submitForEvaluation.getOrElse(false).
func (b *FEProgramSubmitterBase) AllowSubmission() bool {
	return b.frontend.Config().SubmitForEvaluation().GetOrElse(func() bool { return false })
}

// OriginalFrontend is override def originalFrontend: String = originalVerifier.
func (b *FEProgramSubmitterBase) OriginalFrontend() string {
	return b.Self().(FEProgramSubmitter).OriginalVerifier()
}

// OriginalVerifier is override def originalVerifier: String = frontend.getVerifierName.capitalize.
func (b *FEProgramSubmitterBase) OriginalVerifier() string {
	name := b.frontend.GetVerifierName()
	if name == "" {
		return name
	}
	first, size := utf8.DecodeRuneInString(name)
	return string(unicode.ToUpper(first)) + name[size:]
}

// Succeeded is override def succeeded: Boolean = didVerSucceed(frontend.getVerificationResult).
func (b *FEProgramSubmitterBase) Succeeded() bool {
	return b.Self().(FEProgramSubmitter).DidVerSucceed(b.frontend.GetVerificationResult())
}

// Runtime is override def runtime: Long = frontend.getTime.
func (b *FEProgramSubmitterBase) Runtime() int64 { return b.frontend.GetTime() }

// Frontend is the protected val frontend: SilFrontend.
func (b *FEProgramSubmitterBase) Frontend() SilFrontend { return b.frontend }

// SetArgs is FEProgramSubmitter.setArgs(arguments).
// The upstream filter is `arguments.filter(a => a != "--submitForEvaluation" && !a.endsWith(".vpr"))`.
func (b *FEProgramSubmitterBase) SetArgs(arguments []string) {
	filtered := make([]string, 0, len(arguments))
	for _, a := range arguments {
		if a != "--submitForEvaluation" && !strings.HasSuffix(a, ".vpr") {
			filtered = append(filtered, a)
		}
	}
	b.args = filtered
}

// FileProgramSubmitter is a FEProgramSubmitter implementation that assumes program is available in local file.
// Methods to call before calling submit: setArgs.
type FileProgramSubmitter struct {
	FEProgramSubmitterBase
	programPath string
}

func NewFileProgramSubmitter(fe SilFrontend) *FileProgramSubmitter {
	x := &FileProgramSubmitter{programPath: "", FEProgramSubmitterBase: FEProgramSubmitterBase{frontend: fe}}
	x.InitSelf(x)
	return x
}

// Program is override def program: String = readFileContent(programPath).
func (x *FileProgramSubmitter) Program() string {
	return x.ReadFileContent(x.programPath)
}

// Frontend is the protected val frontend: SilFrontend = fe.
func (x *FileProgramSubmitter) Frontend() SilFrontend { return x.FEProgramSubmitterBase.Frontend() }

// SetArgs is override def setArgs(arguments): finds the .vpr argument and then calls super.setArgs.
func (x *FileProgramSubmitter) SetArgs(arguments []string) {
	x.programPath = ""
	for _, a := range arguments {
		if strings.HasSuffix(a, ".vpr") {
			x.programPath = a
			break
		}
	}
	x.FEProgramSubmitterBase.SetArgs(arguments)
}

// ReadFileContent is the protected def readFileContent(file).
func (x *FileProgramSubmitter) ReadFileContent(file string) string {
	content, err := rt.Try(func() string { return rt.NewPath(file).ReadString() })
	if err != nil {
		return ""
	}
	return content
}

// ViperProgramSubmitter is a FEProgramSubmitter implementation that creates a submission from a program AST,
// for cases where no local file is available.
// Methods to call before calling submit: setProgram and setArgs.
type ViperProgramSubmitter struct {
	FEProgramSubmitterBase
	viperProgram *Program
}

func NewViperProgramSubmitter(fe SilFrontend) *ViperProgramSubmitter {
	x := &ViperProgramSubmitter{viperProgram: nil, FEProgramSubmitterBase: FEProgramSubmitterBase{frontend: fe}}
	x.InitSelf(x)
	return x
}

// SetProgram is ViperProgramSubmitter.setProgram(p).
func (x *ViperProgramSubmitter) SetProgram(p *Program) { x.viperProgram = p }

func (x *ViperProgramSubmitter) Frontend() SilFrontend { return x.FEProgramSubmitterBase.Frontend() }

// Program is override def program: if (viperProgram != null) programToString(viperProgram) else "".
func (x *ViperProgramSubmitter) Program() string {
	if x.viperProgram != nil {
		return x.ProgramToString(x.viperProgram)
	}
	return ""
}
