// Package guard holds small, contract-bearing predicates that the native
// call-lowering path calls before it touches a result tuple. Each function is
// annotated so the verifier can prove the property it is responsible for
// against the code that actually runs. See selfverify/PRODUCTION-GUARD.md.
package guard
