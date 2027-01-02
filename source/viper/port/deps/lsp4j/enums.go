// Protocol enumerations of org.eclipse.lsp4j as used by ViperServer. The API is documented in API.md.
//
// Source: deps lsp4j (library stand-in, not a Viper source file)

package lsp4j

import (
	"fmt"

	"gobra-direct/viper/rt"
)

// An enumeration value is its protocol number. All enumerations with the method protocolNames start at 1,
// so the zero value is Java null; protocolNames lists the Java constants from 1 on.
type protocolEnum interface{ protocolNames() []string }

// checkedValue is the check of the Java forValue methods.
func checkedValue(names []string, value int) int {
	if value < 1 || value > len(names) {
		panic(rt.NewIllegalArgumentException(fmt.Sprintf("Illegal enum value: %d", value)))
	}
	return value
}

func enumName(names []string, value int) string {
	if value < 1 || value > len(names) {
		return "null"
	}
	return names[value-1]
}

type DiagnosticSeverity int

const (
	DiagnosticSeverity_Error   DiagnosticSeverity = 1
	DiagnosticSeverity_Warning DiagnosticSeverity = 2
)

var diagnosticSeverityNames = []string{"Error", "Warning", "Information", "Hint"}

func (DiagnosticSeverity) protocolNames() []string { return diagnosticSeverityNames }
func (v DiagnosticSeverity) String() string        { return enumName(diagnosticSeverityNames, int(v)) }

type DiagnosticTag int

var diagnosticTagNames = []string{"Unnecessary", "Deprecated"}

func (DiagnosticTag) protocolNames() []string { return diagnosticTagNames }
func (v DiagnosticTag) String() string        { return enumName(diagnosticTagNames, int(v)) }

type SymbolKind int

var symbolKindNames = []string{"File", "Module", "Namespace", "Package", "Class", "Method", "Property", "Field",
	"Constructor", "Enum", "Interface", "Function", "Variable", "Constant", "String", "Number", "Boolean", "Array",
	"Object", "Key", "Null", "EnumMember", "Struct", "Event", "Operator", "TypeParameter"}

func SymbolKind_ForValue(value int) SymbolKind { return SymbolKind(checkedValue(symbolKindNames, value)) }

func (SymbolKind) protocolNames() []string { return symbolKindNames }
func (v SymbolKind) String() string        { return enumName(symbolKindNames, int(v)) }

type SymbolTag int

var symbolTagNames = []string{"Deprecated"}

func (SymbolTag) protocolNames() []string { return symbolTagNames }
func (v SymbolTag) String() string        { return enumName(symbolTagNames, int(v)) }

type InlayHintKind int

var inlayHintKindNames = []string{"Type", "Parameter"}

func InlayHintKind_ForValue(value int) InlayHintKind {
	return InlayHintKind(checkedValue(inlayHintKindNames, value))
}

func (InlayHintKind) protocolNames() []string { return inlayHintKindNames }
func (v InlayHintKind) String() string        { return enumName(inlayHintKindNames, int(v)) }

type CompletionItemKind int

var completionItemKindNames = []string{"Text", "Method", "Function", "Constructor", "Field", "Variable", "Class",
	"Interface", "Module", "Property", "Unit", "Value", "Enum", "Keyword", "Snippet", "Color", "File", "Reference",
	"Folder", "EnumMember", "Constant", "Struct", "Event", "Operator", "TypeParameter"}

func CompletionItemKind_ForValue(value int) CompletionItemKind {
	return CompletionItemKind(checkedValue(completionItemKindNames, value))
}

func (CompletionItemKind) protocolNames() []string { return completionItemKindNames }
func (v CompletionItemKind) String() string        { return enumName(completionItemKindNames, int(v)) }

type CompletionItemTag int

var completionItemTagNames = []string{"Deprecated"}

func CompletionItemTag_ForValue(value int) CompletionItemTag {
	return CompletionItemTag(checkedValue(completionItemTagNames, value))
}

func (CompletionItemTag) protocolNames() []string { return completionItemTagNames }
func (v CompletionItemTag) String() string        { return enumName(completionItemTagNames, int(v)) }

type InsertTextFormat int

var insertTextFormatNames = []string{"PlainText", "Snippet"}

func InsertTextFormat_ForValue(value int) InsertTextFormat {
	return InsertTextFormat(checkedValue(insertTextFormatNames, value))
}

func (InsertTextFormat) protocolNames() []string { return insertTextFormatNames }
func (v InsertTextFormat) String() string        { return enumName(insertTextFormatNames, int(v)) }

type FileChangeType int

var fileChangeTypeNames = []string{"Created", "Changed", "Deleted"}

func (FileChangeType) protocolNames() []string { return fileChangeTypeNames }
func (v FileChangeType) String() string        { return enumName(fileChangeTypeNames, int(v)) }

type SignatureHelpTriggerKind int

var signatureHelpTriggerKindNames = []string{"Invoked", "TriggerCharacter", "ContentChange"}

func (SignatureHelpTriggerKind) protocolNames() []string { return signatureHelpTriggerKindNames }
func (v SignatureHelpTriggerKind) String() string {
	return enumName(signatureHelpTriggerKindNames, int(v))
}

type CompletionTriggerKind int

var completionTriggerKindNames = []string{"Invoked", "TriggerCharacter", "TriggerForIncompleteCompletions"}

func (CompletionTriggerKind) protocolNames() []string { return completionTriggerKindNames }
func (v CompletionTriggerKind) String() string        { return enumName(completionTriggerKindNames, int(v)) }

type CodeActionTriggerKind int

var codeActionTriggerKindNames = []string{"Invoked", "Automatic"}

func (CodeActionTriggerKind) protocolNames() []string { return codeActionTriggerKindNames }
func (v CodeActionTriggerKind) String() string        { return enumName(codeActionTriggerKindNames, int(v)) }

// DocumentHighlightKindValue is the type of the constants in DocumentHighlightKind.
type DocumentHighlightKindValue int

var documentHighlightKindNames = []string{"Text", "Read", "Write"}

func (DocumentHighlightKindValue) protocolNames() []string { return documentHighlightKindNames }
func (v DocumentHighlightKindValue) String() string {
	return enumName(documentHighlightKindNames, int(v))
}

var DocumentHighlightKind = struct {
	Text, Read, Write DocumentHighlightKindValue
}{Text: 1, Read: 2, Write: 3}

// TextDocumentSyncKindValue is the type of the constants in TextDocumentSyncKind. It starts at 0, so a nullable
// value is a pointer.
type TextDocumentSyncKindValue int

func (v TextDocumentSyncKindValue) String() string {
	return [...]string{"None", "Full", "Incremental"}[v]
}

var TextDocumentSyncKind = struct {
	None, Full, Incremental TextDocumentSyncKindValue
}{None: 0, Full: 1, Incremental: 2}

// SemanticTokenTypes holds the predefined token types.
var SemanticTokenTypes = struct {
	Namespace, Type, Class, Enum, Interface, Struct, TypeParameter, Parameter, Variable, Property, EnumMember, Event,
	Function, Method, Macro, Keyword, Modifier, Comment, String, Number, Regexp, Operator, Decorator string
}{
	Namespace:     "namespace",
	Type:          "type",
	Class:         "class",
	Enum:          "enum",
	Interface:     "interface",
	Struct:        "struct",
	TypeParameter: "typeParameter",
	Parameter:     "parameter",
	Variable:      "variable",
	Property:      "property",
	EnumMember:    "enumMember",
	Event:         "event",
	Function:      "function",
	Method:        "method",
	Macro:         "macro",
	Keyword:       "keyword",
	Modifier:      "modifier",
	Comment:       "comment",
	String:        "string",
	Number:        "number",
	Regexp:        "regexp",
	Operator:      "operator",
	Decorator:     "decorator",
}

// SemanticTokenModifiers holds the predefined token modifiers.
var SemanticTokenModifiers = struct {
	Declaration, Definition, Readonly, Static, Deprecated, Abstract, Async, Modification, Documentation,
	DefaultLibrary string
}{
	Declaration:    "declaration",
	Definition:     "definition",
	Readonly:       "readonly",
	Static:         "static",
	Deprecated:     "deprecated",
	Abstract:       "abstract",
	Async:          "async",
	Modification:   "modification",
	Documentation:  "documentation",
	DefaultLibrary: "defaultLibrary",
}
