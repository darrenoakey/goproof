# Interface values and calls: what upstream checks

From Gobra v26.09 (`d2c5af5`), read only; nothing has been run. `enc` is
`translator/encodings/interfaces`.

An interface value is a pair of a value and a type (`InterfaceEncoding.scala`).
`T` is a type that is not an interface, `I` one that is, `i` an interface value.

| Construct | Checked | Result | Error, at the expression |
|---|---|---|---|
| `T` value where an `I` is wanted | that `T` has the methods (typing) | the pair of the value and `T` | |
| `I` value where another `I` is wanted | typing | the same pair | |
| zero value, `nil` | | a null value with the type `nil` | |
| `i == j`, `i != j` | that `i` or `j` is comparable; nothing if one is the literal `nil` | equality of the pairs | `comparison_error:incomparable_error` |
| `i == v`, `v` of type `T` | nothing | equality with the pair of `v` and `T` | |
| `i === j` | nothing | equality of the pairs | |
| `i.(T)` | that the type of `i` is `T` | the value | `type_assertion_error:failed_type_assertion` |
| `i.(I)` | that the type of `i` is known to implement `I` | `i` | the same |
| `v, ok := i.(T)` | nothing | `ok` iff the type is `T`; else `v` is the zero value | |
| `v, ok := i.(I)` | as `i.(I)` | `ok` is true | `type_assertion_error:failed_safe_type_assertion` |
| `typeOf(i)`, `type[T]` | nothing | the type | |
| `isComparable(i)`, `isComparable(t)` | nothing | see below | |

- **When two types differ** (`enc/TypeComponentImpl.scala`). Types with different heads
  do: two named types, two sizes of integers, a named type and the struct it stands
  for, structs with other field names. `*T` and `*U` have one head. That they differ
  is known only if the program has a `v, ok := i.(..)` of a pointer type, or an
  interface predicate with a body for one. Without it Gobra reports an error where
  Go would not fail. So do we.
- **Implementing an interface** is an open relation. Known are: each pair for which
  there is a proof, written or generated, or an embedding; that it is transitive;
  that everything implements the empty interface; and that the type of a value of
  static type `I` implements `I`, `nil` included.
- **An integer literal** has the type `integer` in an interface, not `int`: the
  literal has no kind (`Program.scala:1169`) and `implicitConversion` takes its type as
  it is (`Desugar.scala:2489`). So `var x interface{} = 1` and then `x.(int)` should be
  an error in Gobra, where Go gives 1. No fixture shows it. Such a conversion is
  refused until Gobra has confirmed it.
- **Comparable.** A type is, unless it is or contains a slice, a map, a function, a
  channel or an interface. A value whose type is comparable is. So is a value made
  from a `T` with interfaces in it whose contents are comparable. No value is ever
  known to be not comparable, so `i == j` with two slices in them is an error, and
  `!isComparable(i)` cannot be proved for an arbitrary `i`.
- **Refused for now**: `i.(I)` for another `I` than `interface{}`, a value of a type
  with an interface in it, a sized integer, a struct, an array or a slice in an
  interface, and ghost pointers.
- **The value in it.** `i.(T)` and back is `i`, if the type is `T`.

# Calls through an interface

`i.m(a)` (`InterfaceEncoding.scala:94-103`, `CallEncoding.scala:65-77`): first that `i` is
not nil, `precondition_error:receiver_is_nil_error`, then the `requires` of the
interface's method, then its `ensures` is known. All at the call.

- **Which proofs.** One for each method of each type that the file uses as the
  interface, in any place, or names in `T implements I`. The error of a generated one
  is at the method, its contract included.
- **A name in a contract** of an interface is looked up in this order (`NameResolution.scala:402-448`): the
  parameters and the package, an import with a dot, the members of the interface, and last the constructors and
  domain functions of the package. Methods have no entry in the package. So `S() S` is legal with
  a type `S`. A predeclared
  name comes before all members too; a contract that uses a member with one is refused.
- **An interface used as another one** gets no proof upstream, since only methods of
  types are looked at (`GhostMemberTyping.scala:222-232`). If both have the same
  declaration of the method, by embedding, none is needed. Otherwise the file is
  refused: a call would rest on a contract that nobody showed.
- **Refused for now**: pure methods, methods with a termination measure, predicates of
  interfaces, and proofs with a body.
