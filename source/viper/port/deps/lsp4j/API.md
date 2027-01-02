# deps/lsp4j: stand-in for org.eclipse.lsp4j 0.20.1

Go package `lsp4j` at import path `gobra-direct/viper/deps/lsp4j`. Used by `port/server` (ViperServer's LSP frontend).
It has only the API that ViperServer uses, plus the protocol fields needed to read and print the messages.

| File | Content |
|---|---|
| `types.go` | protocol data classes |
| `enums.go` | enumerations with their protocol numbers, semantic token names |
| `either.go` | `Either`, `Either3`, the diagnostic report |
| `reader.go` | Gson's lenient `JsonReader` and `JsonElement`, with its exceptions and their texts |
| `codec.go` | JSON encoding and decoding with Gson's rules |
| `data.go` | structural `Equals`, `HashCode`, `String` |
| `services.go` | server and client interfaces, JSON-RPC method tables, client proxy |
| `endpoint.go` | requests, responses, notifications, errors, cancellation |
| `launcher.go` | `Launcher`, `Builder`, `Content-Length` framing |

## Mapping

| Java | Go |
|---|---|
| `new X(a, b)` | `lsp4j.NewX(a, b)`, with the parameters of the Java constructor that ViperServer calls |
| `getFoo()`, `isFoo()`, `setFoo(v)` | `GetFoo()`, `IsFoo()`, `SetFoo(v)`, only where ViperServer calls them |
| `Position`, `Range`, `Location` | structs with the exported fields `Line`, `Character`; `Start`, `End`; `URI`, `Range` |
| nullable `String`, `Integer`, `Boolean` | pointer in getters (`GetTriggerCharacter() *string`), plain value in setters |
| `SignatureHelp.getActiveSignature()` | `GetActiveSignature() int`; panics with a NullPointerException for null, like Scala's unboxing |
| `Either<L, R>` as a method result | `*lsp4j.Either[L, R]`, from `EitherForLeft[L, R](l)` and `EitherForRight[L, R](r)` |
| `Either<L, R>` as a constructor or setter argument | `rt.Either[L, R]` |
| `Either3.forFirst(x)` | `Either3ForFirst[A, B, C](x)` |
| `Tuple.Two<Integer, Integer>` | `rt.Tuple2[int, int]` |
| `new DocumentSymbol(.., detail, children)` | `detail` is an `rt.Option[string]`; `None` is null |
| `Map<String, List<TextEdit>>` | `rt.Map[string, []*TextEdit]` |
| `SymbolKind.forValue(n)` | `SymbolKind_ForValue(n)`; panics with an IllegalArgumentException for an unknown number |
| `DiagnosticSeverity.Error` | `DiagnosticSeverity_Error` |
| `DocumentHighlightKind.Read`, `TextDocumentSyncKind.Incremental` | same spelling; the types are `DocumentHighlightKindValue` and `TextDocumentSyncKindValue` |
| `SemanticTokenTypes.Class` | `SemanticTokenTypes.Class` |
| `CompletableFuture<T>` | `CompletableFuture[T]`, an alias of `rt.Future[T]`: `Done() <-chan struct{}`, `Value() (T, error)` |
| `new Launcher.Builder<T>()` ... `.create()` | `NewBuilder[T]()` ... `.Create()` |
| `setRemoteInterface(classOf[T])` | `SetRemoteInterface(func(Endpoint) T)`: Go cannot create a proxy from an interface |
| `launcher.startListening().get()` | `launcher.StartListening().Get()` |
| `@JsonRequest`, `@JsonNotification` | methods `JsonRequests()` and `JsonNotifications()` of the local service, returning `map[string]string` from JSON-RPC method to Go member |

The server must declare `JobFuture[T]` as an alias of `CompletableFuture[T]`, and `LSPPosition`, `LSPRange` and
`LSPLocation` as aliases of `Position`, `Range` and `Location`. Go compares the method signatures of interfaces by type
identity, so types with the same shape are not enough.

## JSON

* The codec uses reflection on the fields, also unexported ones. The JSON name is the field name without a trailing
  underscore, or the name in a `json` tag. This works for the protocol classes of `port/server` too.
* A type with `MarshalJSON` or `UnmarshalJSON` is handled by that method.
* A nil pointer, slice or interface field is omitted, and so is a zero enumeration value. The tag option `null` writes
  null instead, for the fields for which a type adapter of LSP4J does so.
* Strings are escaped for HTML (`<`, `>`, `&`, `=`, `'`), doubles are written like `1.0`, and NaN is an error, as in Gson.
* Constructors and setters turn a nil slice into an empty list, because a Scala collection is never null. Constructors
  panic with a NullPointerException for a nil object in a `@NonNull` property.
* Reading is lenient, as in Gson. Unknown members are ignored. JSON null leaves primitives unchanged and makes strings `""`.
* An unknown enumeration number is read as null; a constant may also be given by its name.
* A single value is accepted for a list. The kind of the JSON token selects the alternative of an `Either`.
* `capabilities`, `initializationOptions`, `settings`, `options` and `data` are kept as raw JSON when read.

## JSON-RPC

* Notifications and the start of each request run on the listening goroutine, in the order of arrival. Responses are
  written when the returned future completes.
* A member may return a future with `Value() (T, error)`, or one with `Failure() any`. The latter is a `Future[Unit]`,
  whose result is `{}` as with Gson.
* `$/cancelRequest` for a pending request answers it with -32800. The computation itself goes on and its result is
  dropped. The ids `1` and `"1"` are the same.
* An unknown request is answered with -32601. An unknown method starting with `$/` is ignored, or answered with null.
* Params that cannot be read are answered with -32700 and the exception as `data`. As in LSP4J, a token that fits no
  alternative of an `Either`, or a non-integral enumeration number, is only logged and the request is not answered.
* A future that fails with a `ResponseErrorException` is answered with the error that it carries. Any other failure, and
  every panic of the member itself, is answered with -32603 and the stack trace as `data`.
* The default methods of the Java services that ViperServer does not override are answered with -32603
  (UnsupportedOperationException), except `textDocument/willSave`, which does nothing.
* A notification method called as a request is run but not answered.
* Requests sent to the client have string ids. A failed write fails the future with a JsonRpcException.
* The listening task ends when the input ends or is closed.

## Decoding a result

`Decode(raw json.RawMessage, target *T) error` is `Gson.fromJson` for results of `Endpoint.Request`. A result of the
wrong type is a MessageIssueException.

## Differences from LSP4J

Compared with the sources of org.eclipse.lsp4j 0.20.1, org.eclipse.lsp4j.jsonrpc 0.20.1 and Gson 2.10.1,
by reading only: the Go code has not been compiled or run.

* `String()` of the data classes follows Xtext's `ToStringBuilder`, whose source was not available, so its layout is not
  compared. It leaves out the Java properties that ViperServer never sets, which Java prints as null.
* `capabilities` and `options` are not checked against their Java types, and neither are the params of default methods
  that ViperServer does not override: those classes are not in the package.
* A result is decoded by the caller and not while the response is read, because `Endpoint.Request` does not know its type.
  Positions in its exception texts, which are not shown, therefore differ.
* A string or a primitive cannot be null: a missing string is read as `""`, and missing `contentChanges` are nil instead of
  an empty list. Null for either has no NullPointerException in the caller.
* Stack traces show Go frames, and Go runtime errors keep their Go text. For ViperServer's own methods the log names the
  JSON-RPC method instead of the Java method. Log messages have the default format of `java.util.logging`, always in
  English, and logging cannot be configured.
* I/O errors get the Java text only for closed, reset and timed-out streams; there is no Java text for the others.
* UTF-8, US-ASCII, ISO-8859-1 and UTF-16 content is accepted; Java knows more charsets, which no LSP client uses.
  Malformed UTF-8 may give a different number of replacement characters.
* A nil list as the result of a request is `[]`, because the Go code does not distinguish it from an empty list.
* `HashCode` is consistent with `Equals`, but its numbers differ from Java's, because `rt.Hash` differs for strings.
* `Equals` compares two `WorkspaceEdit` objects including the insertion history of their maps. ViperServer never does this.
