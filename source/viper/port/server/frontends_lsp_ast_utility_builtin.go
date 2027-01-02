// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2024 ETH Zurich.

// Source: ViperServer src/main/scala/viper/server/frontends/lsp/ast/utility/Builtin.scala

package server

import "gobra-direct/viper/rt"
type BuiltinFeature interface{ Is_BuiltinFeature(); Description()string }
type BuiltinFeatureObjT struct{_ byte}
var BuiltinFeatureObj=&BuiltinFeatureObjT{}
type ImportT struct{_ byte}
var Import=&ImportT{}
func(*ImportT)Is_BuiltinFeature(){}
func(*ImportT)Description()string{return "Local Import:\n```\nimport \"path/to/local.vpr\"\n```\nStandard Import:\n```\nimport <path/to/provided.vpr>\n```\nImports provide a simple mechanism for splitting a Viper program across several source files using the local import. Further, it also makes it possible to make use of programs provided by Viper using the standard import.\n - A relative or absolute path to a Viper file may be used (according to the Java/Unix style)\n - `import` adds the imported program as a preamble to the current one\n - Transitive imports are supported and resolved via depth-first traversal of the import graph\n - The depth-first traversal mechanism enforces that each Viper file is imported at most once, including in the cases of multiple (indirect) imports of the same file or of recursive imports.\n  "}
func(*ImportT)ProductPrefix()string{return "Import"}
func(*ImportT)ProductElements()[]any{return nil}
type MacroT struct{_ byte}
var Macro=&MacroT{}
func(*MacroT)Is_BuiltinFeature(){}
func(*MacroT)Description()string{return "C-style, syntactically expanded macro.\nMacros are not type-checked until after expansion. However, macro bodies must be well-formed assertions/statements.\nMacros may have any number of (untyped) parameter names (e.g. a and b above).\nThere are two kinds of macros:\n - Macros defining assertions (or expressions or types) include the macro definition whitespace-separated afterwards (e.g. plus above)\n - Macros defining statements include their definitions within braces (e.g. link above)\n  "}
func(*MacroT)ProductPrefix()string{return "Macro"}
func(*MacroT)ProductElements()[]any{return nil}
type FieldT struct{_ byte}
var Field=&FieldT{}
func(*FieldT)Is_BuiltinFeature(){}
func(*FieldT)Description()string{return "Every object has all fields (there are no classes in Viper).\nReasoning about the heap of a Viper program is governed by field permissions,\nwhich specify the heap locations that a statement, an expression or an assertion may access (read and/or modify).\nHeap locations can be accessed only if the corresponding permission is held by the currently verified method.\nThe simplest form of field permission is the exclusive permission to a heap location x.f;\nit expresses that the current method may read and write to the location, whereas other methods or threads are not allowed to access it in any way.\n  "}
func(*FieldT)ProductPrefix()string{return "Field"}
func(*FieldT)ProductElements()[]any{return nil}
type MethodT struct{_ byte}
var Method=&MethodT{}
func(*MethodT)Is_BuiltinFeature(){}
func(*MethodT)Description()string{return "Methods can be viewed as a means of abstraction over a sequence of operations (i.e. the execution of a potentially-unbounded number of statements). The caller of a method observes its behavior exclusively through the method's signature and its specification (its preconditions and postconditions). Viper method calls are treated modularly: for the caller of a method, the method's implementation can be thought of as invisible. Calling a method may result in modifications to the program state, therefore method calls cannot be used in specifications. On the one hand, the caller of a method must first satisfy the assertions in its precondition in order to obtain the assertions from its postcondition. On the other hand, in order to verify a method itself, Viper must prove that the method's implementation adheres to the method's specification.   "}
func(*MethodT)ProductPrefix()string{return "Method"}
func(*MethodT)ProductElements()[]any{return nil}
type FunctionT struct{_ byte}
var Function=&FunctionT{}
func(*FunctionT)Is_BuiltinFeature(){}
func(*FunctionT)Description()string{return "Functions can be viewed as a means of abstraction over (potentially state-dependent) expressions. Generally, the caller of a function observes three things. First, the precondition of the function is checked in the state in which the function is called. The precondition may include assertions denoting resources, such as permissions to field locations that the the function may read from. Second, the function application's result value is equated with the expression in the function's body (if provided); note that this usage of the function's implementation is a difference from the handling of methods. Third, the function's postconditions are assumed. The postcondition of a function may not contain resource assertions (e.g. denoting field permissions): all resources from the precondition are automatically returned after the function application.   "}
func(*FunctionT)ProductPrefix()string{return "Function"}
func(*FunctionT)ProductElements()[]any{return nil}
type PredicateT struct{_ byte}
var Predicate=&PredicateT{}
func(*PredicateT)Is_BuiltinFeature(){}
func(*PredicateT)Description()string{return "Predicates can be viewed as a means of abstraction over assertions (including resources such as field permissions). The body of a predicate is an assertion. Unlike functions, predicates are not automatically inlined: to replace a predicate with its body, Viper provides an explicit `unfold` statement. An `unfold` is an operation that changes the program state, replacing the predicate resource with the assertions specified by its body. The dual operation is called a `fold`: folding a predicate replaces the resources specified by its body with an instance of the predicate itself.   "}
func(*PredicateT)ProductPrefix()string{return "Predicate"}
func(*PredicateT)ProductElements()[]any{return nil}
type DomainT struct{_ byte}
var Domain=&DomainT{}
func(*DomainT)Is_BuiltinFeature(){}
func(*DomainT)Description()string{return "Domains enable the definition of additional types, mathematical functions, and axioms that provide their properties. Syntactically, domains consist of a name (for the newly-introduced type), and a block in which a number of function declarations and axioms can be introduced.   "}
func(*DomainT)ProductPrefix()string{return "Domain"}
func(*DomainT)ProductElements()[]any{return nil}
type DomainFunctionT struct{_ byte}
var DomainFunction=&DomainFunctionT{}
func(*DomainFunctionT)Is_BuiltinFeature(){}
func(*DomainFunctionT)Description()string{return "The functions declared in a domain are global: one can apply them in any other scope of the Viper program. Domain functions cannot have preconditions; they can be applied in any state. They are also always abstract, i.e., cannot have a defined body. The typical way to attach any meaning to these otherwise-uninterpreted functions, is via domain axioms.   "}
func(*DomainFunctionT)ProductPrefix()string{return "DomainFunction"}
func(*DomainFunctionT)ProductElements()[]any{return nil}
type DomainAxiomT struct{_ byte}
var DomainAxiom=&DomainAxiomT{}
func(*DomainAxiomT)Is_BuiltinFeature(){}
func(*DomainAxiomT)Description()string{return "Domain axioms are global: they define properties of the program which are assumed to hold in all states. Since there is no restriction on the states to which an axiom applies, it must be well-defined in all states; for this reason, domain axioms cannot refer to the values of heap locations, nor to permission amounts (e.g., via perm expressions). In practice, domain axioms are standard (often quantified) first-order logic assertions. Axiom names are used only for readability of the code, but are currently not optional.   "}
func(*DomainAxiomT)ProductPrefix()string{return "DomainAxiom"}
func(*DomainAxiomT)ProductElements()[]any{return nil}
type AssertT struct{_ byte}
var Assert=&AssertT{}
func(*AssertT)Is_BuiltinFeature(){}
func(*AssertT)Description()string{return "The informal semantics of `assert A` is as follows:\n 1. Assert that all value constraints in `A` hold; if not, verification fails\n 2. Assert that all permissions denoted (via accessibility predicates) by `A` are currently held; if not, verification fails\n  "}
func(*AssertT)ProductPrefix()string{return "Assert"}
func(*AssertT)ProductElements()[]any{return nil}
type AssumeT struct{_ byte}
var Assume=&AssumeT{}
func(*AssumeT)Is_BuiltinFeature(){}
func(*AssumeT)Description()string{return "The informal semantics of `assume A` is as follows:\n 1. Assume that all value constraints in `A` hold\n  "}
func(*AssumeT)ProductPrefix()string{return "Assume"}
func(*AssumeT)ProductElements()[]any{return nil}
type ExhaleT struct{_ byte}
var Exhale=&ExhaleT{}
func(*ExhaleT)Is_BuiltinFeature(){}
func(*ExhaleT)Description()string{return "The informal semantics of `exhale A` is as follows:\n 1. Assert that all value constraints in `A` hold; if not, verification fails\n 2. Assert that all permissions denoted (via accessibility predicates) by `A` are currently held; if not, verification fails\n 3. Remove the permissions denoted by `A`\n  "}
func(*ExhaleT)ProductPrefix()string{return "Exhale"}
func(*ExhaleT)ProductElements()[]any{return nil}
type InhaleT struct{_ byte}
var Inhale=&InhaleT{}
func(*InhaleT)Is_BuiltinFeature(){}
func(*InhaleT)Description()string{return "The informal semantics of `inhale A` is as follows:\n 1. Add the permissions denoted by `A` to the program state\n 2. Assume that all value constraints in `A` hold\n  "}
func(*InhaleT)ProductPrefix()string{return "Inhale"}
func(*InhaleT)ProductElements()[]any{return nil}
type LocalVarDeclT struct{_ byte}
var LocalVarDecl=&LocalVarDeclT{}
func(*LocalVarDeclT)Is_BuiltinFeature(){}
func(*LocalVarDeclT)Description()string{return "Local variable declarations are used to introduce new variables in the current scope. The type of the variable is specified explicitly, and the variable may optionally be initialized. If a variable is not initialized, its value is defined but unknown.   "}
func(*LocalVarDeclT)ProductPrefix()string{return "LocalVarDecl"}
func(*LocalVarDeclT)ProductElements()[]any{return nil}
type FoldT struct{_ byte}
var Fold=&FoldT{}
func(*FoldT)Is_BuiltinFeature(){}
func(*FoldT)Description()string{return "A fold operation exchanges a predicate body for a predicate instance; roughly speaking, the body is exhaled, and the instance inhaled. However, in contrast to a standard exhale operation, this exhale does not remove information about the locations whose permissions have been exhaled because these permissions are still held, but folded into a predicate.   "}
func(*FoldT)ProductPrefix()string{return "Fold"}
func(*FoldT)ProductElements()[]any{return nil}
type UnfoldT struct{_ byte}
var Unfold=&UnfoldT{}
func(*UnfoldT)Is_BuiltinFeature(){}
func(*UnfoldT)Description()string{return "An unfold operation exchanges a predicate instance for its body; roughly speaking, the instance is exhaled, and the body inhaled. However, in contrast to a standard exhale operation, this exhale does not remove information about the locations whose permissions have been exhaled because these permissions are still held, but no longer folded into a predicate.   "}
func(*UnfoldT)ProductPrefix()string{return "Unfold"}
func(*UnfoldT)ProductElements()[]any{return nil}
type NewT struct{_ byte}
var New=&NewT{}
func(*NewT)Is_BuiltinFeature(){}
func(*NewT)Description()string{return "A `new` statement creates a new object and inhales exclusive permission to all (possibly none) fields listed comma-separated within the parentheses. As a special case, `x := new(*)` inhales permission to all fields declared in the Viper program. Note that neither method calls nor object creation are expressions. Hence, they must not occur as receivers, method arguments, etc.; instead of nesting these constructs, one typically assigns their results first to local variables, and then uses these.   "}
func(*NewT)ProductPrefix()string{return "New"}
func(*NewT)ProductElements()[]any{return nil}
type PackageT struct{_ byte}
var Package=&PackageT{}
func(*PackageT)Is_BuiltinFeature(){}
func(*PackageT)Description()string{return "There are two ways in which a magic wand instance can be added to the resources held in the program state: they can be inhaled (just as any other Viper resource), or we can instruct Viper to construct a new magic wand instance with a `package` statement. A `package` statement consists of the keyword followed by the desired magic wand instance, along with an optional block of code delimited by braces. The role of a `package` statement is to create (and justify the creation of) a new magic wand instance in the following way:   \n - A subset of the resources held in the current state must be identified as necessary for justifying the new magic wand instance.\nThese must be sufficient resources to ensure that, given the additional resources described in the wand left-hand-side,\nthose on the wand's right-hand-side can be produced. This set of resources is taken from the current state,\nand is called the footprint of the newly-created magic wand instance.\n - The `package` operation must check that, given the selected footprint of resources from the current state,\nin any heap in which the wand's left-hand-side assertion is held, the combination of these resources can be exchanged for the wand right-hand-side.\nAny field locations framed by permissions in the wand's footprint will be assumed to be unchanged for this check.\nThe check is made during the `package` operation by successively attempting to match the resources required on the right-hand-side with resources provided on the left;\nif not found on the left-hand-side, the resources must instead be found in the current state (or else the `package` operation fails with a verification error),\nand are taken for the wand's footprint.\n - It is often the case that the combination of the wand's left-hand-side and footprint do not directly yield the wand's right-hand-side,\nbut instead can do so after a number of additional operations are performed. These operations can be specified in the block attached to the package statement.\n  "}
func(*PackageT)ProductPrefix()string{return "Package"}
func(*PackageT)ProductElements()[]any{return nil}
type ApplyT struct{_ byte}
var Apply=&ApplyT{}
func(*ApplyT)Is_BuiltinFeature(){}
func(*ApplyT)Description()string{return "A magic wand instance `A --* B` abstractly represents a resource which, if combined with the resources represented by `A`, can be exchanged for the resources represented by `B`. For example, `A` could represent the permissions to the postfix of a linked-list (where we are now), and `B` could represent the permissions to the entire list; the magic wand then abstractly represents the leftover permissions to the prefix of the list. In this case, both the postfix `A` and a magic wand `A --* B` could be given up, to reobtain `B`, describing the entire list. This “giving up” step, is called applying the magic wand, and is directed in Viper with an `apply` statement.   "}
func(*ApplyT)ProductPrefix()string{return "Apply"}
func(*ApplyT)ProductElements()[]any{return nil}
// TODO: quasihavoc
// TODO: quasihavocall
// TODO: While
// TODO: If
// TODO: Goto
// TODO: Label
// TODO: Seq, Set, Multiset, union, intersection, setminus, subset
// TODO: Map, range, domain
// TODO: Unfolding, Applying
// TODO: Old, Let, Forall, Exists, Forperm
type OldT struct{_ byte}
var Old=&OldT{}
func(*OldT)Is_BuiltinFeature(){}
func(*OldT)Description()string{return "Evaluates the wrapped expression in a different (older) version of the heap. For an unlabelled `old(e)` this is the heap at the start of the current method call. For a labelled `old[l](e)`, it is the heap at the position of the label `l`. For the labelled old to be well-defined, the label `l` must be in the same method as the old expression, and must have been encountered by the time the old expression is evaluated. Old expressions cannot be used in functions, predicates or preconditions (labelled old also cannot be used in postconditions: they would be meaningless for the caller). It is not supported to refer back to a label inside a loop body from outside of the loop body. Note that old expressions do not affect the value of variable references; `old(x.f)`, for example, evaluates to the value that the field `f` of the object that the variable `x` currently points to had at the beginning of the method. That is to say, variables are unaffected by old expressions and will always use their current value.   "}
func(*OldT)ProductPrefix()string{return "Old"}
func(*OldT)ProductElements()[]any{return nil}

// TODO: acc, wildcard, write, none, epsilon, perm, unique
type DefaultCompletionProposalsT struct{_ byte}
var DefaultCompletionProposals=&DefaultCompletionProposalsT{}
func(*DefaultCompletionProposalsT)Is_HasCompletionProposals(){}
func(*DefaultCompletionProposalsT)ProductPrefix()string{return "DefaultCompletionProposals"}
func(*DefaultCompletionProposalsT)ProductElements()[]any{return nil}
func(*DefaultCompletionProposalsT)KeywordScope(scope SuggestionScope)*SuggestionBound {
 return NewSuggestionBound(rt.None[*RangePosition](),rt.EmptyMap[SuggestionScope,int8]().Updated(scope,0),rt.None[rt.Map[rune,int8]]())
}

func(o *DefaultCompletionProposalsT)Member(keyword,detail,completion string,doc BuiltinFeature)*CompletionProposal{
 description:=rt.None[string]()
 if doc!=nil{description=rt.Some(doc.Description())}
 return NewCompletionProposal(keyword,CompletionKind.Keyword(),rt.None[string](),rt.None[string](),rt.Some(completion),InsertTextFormat.Snippet(),nil,rt.Some(detail),description,o.KeywordScope(MemberScope))
}
func(o *DefaultCompletionProposalsT)DomainMember(keyword,detail,completion string,doc BuiltinFeature)*CompletionProposal{
 description:=rt.None[string]()
 if doc!=nil{description=rt.Some(doc.Description())}
 return NewCompletionProposal(keyword,CompletionKind.Keyword(),rt.None[string](),rt.None[string](),rt.Some(completion),InsertTextFormat.Snippet(),nil,rt.Some(detail),description,o.KeywordScope(DomainScope))
}
func(o *DefaultCompletionProposalsT)ExprStmt(keyword,detail string,doc BuiltinFeature)*CompletionProposal{
 description:=rt.None[string]()
 if doc!=nil{description=rt.Some(doc.Description())}
 return NewCompletionProposal(keyword,CompletionKind.Keyword(),rt.None[string](),rt.None[string](),rt.Some(keyword+" ${1:true}"),InsertTextFormat.Snippet(),nil,rt.Some(detail),description,o.KeywordScope(StatementScope))
}
func(o *DefaultCompletionProposalsT)Members()[]*CompletionProposal{return []*CompletionProposal{
 o.Member("method","Viper Member","method ${1:foo}(${2:arg:Int}) returns (${3:res:Int})\n  requires ${4:true}\n  ensures ${5:true}\n{\n  ${6:assume true}\n}",Method),
 o.Member("function","Viper Member","function ${1:foo}(${2:arg:Int}): ${3:Bool}\n  requires ${4:true}\n  ensures ${5:true}\n{\n  ${6:true}\n}",Function),
 o.Member("predicate","Viper Member","predicate ${1:foo}(${2:arg:Ref}) {\n  ${6:true}\n}",Predicate),
 o.Member("domain","Viper Member","domain ${1:MyType[T]} {\n  ${2}\n}",Domain),
}}
func(o *DefaultCompletionProposalsT)DomainMembers()[]*CompletionProposal{return []*CompletionProposal{
 o.DomainMember("function","Viper Domain Member","function ${1:foo}(${2:arg:Int}): ${3:Bool}",DomainFunction),
 o.DomainMember("axiom","Viper Domain Member","predicate ${1:foo}(${2:arg:Ref}) {\n  ${6:true}\n}",DomainAxiom),
}}
func(o *DefaultCompletionProposalsT)Statements()[]*CompletionProposal{return []*CompletionProposal{
 o.ExprStmt("assert","Viper Statement",Assert),
 o.ExprStmt("assume","Viper Statement",Assume),
 o.ExprStmt("exhale","Viper Statement",Exhale),
 o.ExprStmt("inhale","Viper Statement",Inhale),
}}
func(o *DefaultCompletionProposalsT)GetCompletionProposals()[]*CompletionProposal{ return rt.Concat(rt.Concat(o.Members(),o.DomainMembers()),o.Statements()) }
