// This Source Code Form is subject to the terms of the Mozilla Public
// License, v. 2.0. If a copy of the MPL was not distributed with this
// file, You can obtain one at http://mozilla.org/MPL/2.0/.
//
// Copyright (c) 2011-2020 ETH Zurich.

package reporting

// VerifierError.scala:150.
type AssignmentError struct{ verificationErrorCore }

func NewAssignmentError(info *SourceVerifierInfo) *AssignmentError {
	e := &AssignmentError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*AssignmentError) LocalID() string      { return "assignment_error" }
func (*AssignmentError) LocalMessage() string { return "Assignment might fail" }

// VerifierError.scala:155.
type TypeAssertionError struct{ verificationErrorCore }

func NewTypeAssertionError(info *SourceVerifierInfo) *TypeAssertionError {
	e := &TypeAssertionError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*TypeAssertionError) LocalID() string      { return "type_assertion_error" }
func (*TypeAssertionError) LocalMessage() string { return "Type assertion might fail" }

// VerifierError.scala:160.
type ComparisonError struct{ verificationErrorCore }

func NewComparisonError(info *SourceVerifierInfo) *ComparisonError {
	e := &ComparisonError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*ComparisonError) LocalID() string      { return "comparison_error" }
func (*ComparisonError) LocalMessage() string { return "Comparison might panic" }

// VerifierError.scala:165.
type CallError struct{ verificationErrorCore }

func NewCallError(info *SourceVerifierInfo) *CallError {
	e := &CallError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*CallError) LocalID() string      { return "call_error" }
func (*CallError) LocalMessage() string { return "Call might fail" }

// VerifierError.scala:170.
type LoadError struct{ verificationErrorCore }

func NewLoadError(info *SourceVerifierInfo) *LoadError {
	e := &LoadError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*LoadError) LocalID() string      { return "load_error" }
func (*LoadError) LocalMessage() string { return "Reading might fail" }

// VerifierError.scala:175.
type PostconditionError struct{ verificationErrorCore }

func NewPostconditionError(info *SourceVerifierInfo) *PostconditionError {
	e := &PostconditionError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*PostconditionError) LocalID() string      { return "postcondition_error" }
func (*PostconditionError) LocalMessage() string { return "Postcondition might not hold" }

// VerifierError.scala:185.
type AssertError struct{ verificationErrorCore }

func NewAssertError(info *SourceVerifierInfo) *AssertError {
	e := &AssertError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*AssertError) LocalID() string      { return "assert_error" }
func (*AssertError) LocalMessage() string { return "Assert might fail" }

// VerifierError.scala:190.
type AssertByError struct{ verificationErrorCore }

func NewAssertByError(info *SourceVerifierInfo) *AssertByError {
	e := &AssertByError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*AssertByError) LocalID() string      { return "assert_by_error" }
func (*AssertByError) LocalMessage() string { return "Assert by might fail" }

// VerifierError.scala:195.
type AssignSuchThatError struct{ verificationErrorCore }

func NewAssignSuchThatError(info *SourceVerifierInfo) *AssignSuchThatError {
	e := &AssignSuchThatError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*AssignSuchThatError) LocalID() string      { return "assign_such_that_error" }
func (*AssignSuchThatError) LocalMessage() string { return "Assignment might fail" }

// VerifierError.scala:200.
type RefuteError struct{ verificationErrorCore }

func NewRefuteError(info *SourceVerifierInfo) *RefuteError {
	e := &RefuteError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*RefuteError) LocalID() string { return "refute_error" }
func (*RefuteError) LocalMessage() string {
	return "Refute statement failed. Assertion is either unreachable or it always holds"
}

// VerifierError.scala:207.
type ExhaleError struct{ verificationErrorCore }

func NewExhaleError(info *SourceVerifierInfo) *ExhaleError {
	e := &ExhaleError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*ExhaleError) LocalID() string      { return "exhale_error" }
func (*ExhaleError) LocalMessage() string { return "Exhale might fail" }

// VerifierError.scala:212.
type InhaleError struct{ verificationErrorCore }

func NewInhaleError(info *SourceVerifierInfo) *InhaleError {
	e := &InhaleError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*InhaleError) LocalID() string      { return "inhale_error" }
func (*InhaleError) LocalMessage() string { return "Inhale might fail" }

// VerifierError.scala:217.
type FoldError struct{ verificationErrorCore }

func NewFoldError(info *SourceVerifierInfo) *FoldError {
	e := &FoldError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*FoldError) LocalID() string      { return "fold_error" }
func (*FoldError) LocalMessage() string { return "Fold might fail" }

// VerifierError.scala:222.
type UnfoldError struct{ verificationErrorCore }

func NewUnfoldError(info *SourceVerifierInfo) *UnfoldError {
	e := &UnfoldError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*UnfoldError) LocalID() string      { return "unfold_error" }
func (*UnfoldError) LocalMessage() string { return "Unfold might fail" }

// VerifierError.scala:227.
type LoopInvariantPreservationError struct{ verificationErrorCore }

func NewLoopInvariantPreservationError(info *SourceVerifierInfo) *LoopInvariantPreservationError {
	e := &LoopInvariantPreservationError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*LoopInvariantPreservationError) LocalID() string { return "invariant_preservation_error" }
func (*LoopInvariantPreservationError) LocalMessage() string {
	return "Loop invariant might not be preserved"
}

// VerifierError.scala:232.
type LoopInvariantEstablishmentError struct{ verificationErrorCore }

func NewLoopInvariantEstablishmentError(info *SourceVerifierInfo) *LoopInvariantEstablishmentError {
	e := &LoopInvariantEstablishmentError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*LoopInvariantEstablishmentError) LocalID() string { return "invariant_establishment_error" }
func (*LoopInvariantEstablishmentError) LocalMessage() string {
	return "Loop invariant might not be established"
}

// VerifierError.scala:237.
type LoopInvariantNotWellFormedError struct{ verificationErrorCore }

func NewLoopInvariantNotWellFormedError(info *SourceVerifierInfo) *LoopInvariantNotWellFormedError {
	e := &LoopInvariantNotWellFormedError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*LoopInvariantNotWellFormedError) LocalID() string { return "invariant_not_well_formed" }
func (*LoopInvariantNotWellFormedError) LocalMessage() string {
	return "Loop invariant is not well-formed"
}

// VerifierError.scala:242.
type MagicWandNotWellformedError struct{ verificationErrorCore }

func NewMagicWandNotWellformedError(info *SourceVerifierInfo) *MagicWandNotWellformedError {
	e := &MagicWandNotWellformedError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*MagicWandNotWellformedError) LocalID() string { return "wand_not_wellformed" }
func (*MagicWandNotWellformedError) LocalMessage() string {
	return "Magic wand might not be well-formed."
}

// VerifierError.scala:247.
type MethodContractNotWellFormedError struct{ verificationErrorCore }

func NewMethodContractNotWellFormedError(info *SourceVerifierInfo) *MethodContractNotWellFormedError {
	e := &MethodContractNotWellFormedError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*MethodContractNotWellFormedError) LocalID() string { return "contract_not_well_formed" }
func (*MethodContractNotWellFormedError) LocalMessage() string {
	return "Method contract is not well-formed"
}

// VerifierError.scala:252.
type PackageFailedError struct{ verificationErrorCore }

func NewPackageFailedError(info *SourceVerifierInfo) *PackageFailedError {
	e := &PackageFailedError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*PackageFailedError) LocalID() string      { return "package_failed" }
func (*PackageFailedError) LocalMessage() string { return "Packaging wand might fail" }

// VerifierError.scala:257.
type ApplyFailed struct{ verificationErrorCore }

func NewApplyFailed(info *SourceVerifierInfo) *ApplyFailed {
	e := &ApplyFailed{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*ApplyFailed) LocalID() string      { return "apply_failed" }
func (*ApplyFailed) LocalMessage() string { return "Applying wand might fail" }

// VerifierError.scala:262.
type PredicateNotWellFormedError struct{ verificationErrorCore }

func NewPredicateNotWellFormedError(info *SourceVerifierInfo) *PredicateNotWellFormedError {
	e := &PredicateNotWellFormedError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*PredicateNotWellFormedError) LocalID() string      { return "predicate_not_well_defined" }
func (*PredicateNotWellFormedError) LocalMessage() string { return "Predicate body is not well-formed" }

// VerifierError.scala:267.
type PureFunctionNotWellFormedError struct{ verificationErrorCore }

func NewPureFunctionNotWellFormedError(info *SourceVerifierInfo) *PureFunctionNotWellFormedError {
	e := &PureFunctionNotWellFormedError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*PureFunctionNotWellFormedError) LocalID() string { return "pure_function_not_well_defined" }
func (*PureFunctionNotWellFormedError) LocalMessage() string {
	return "The pure function is not well-formed"
}

// VerifierError.scala:272.
type ImpreciseContractNotWellFormedError struct{ verificationErrorCore }

func NewImpreciseContractNotWellFormedError(info *SourceVerifierInfo) *ImpreciseContractNotWellFormedError {
	e := &ImpreciseContractNotWellFormedError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*ImpreciseContractNotWellFormedError) LocalID() string {
	return "imprecise_contract_not_well_formed"
}
func (*ImpreciseContractNotWellFormedError) LocalMessage() string {
	return "Contract is not well-formed"
}

// VerifierError.scala:277.
type IfError struct{ verificationErrorCore }

func NewIfError(info *SourceVerifierInfo) *IfError {
	e := &IfError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*IfError) LocalID() string      { return "conditional_error" }
func (*IfError) LocalMessage() string { return "Conditional statement might fail" }

// VerifierError.scala:282.
type ForLoopError struct{ verificationErrorCore }

func NewForLoopError(info *SourceVerifierInfo) *ForLoopError {
	e := &ForLoopError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*ForLoopError) LocalID() string      { return "for_loop_error" }
func (*ForLoopError) LocalMessage() string { return "For loop statement might fail" }

// VerifierError.scala:287.
type OverflowError struct{ verificationErrorCore }

func NewOverflowError(info *SourceVerifierInfo) *OverflowError {
	e := &OverflowError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*OverflowError) LocalID() string      { return "integer_overflow_error" }
func (*OverflowError) LocalMessage() string { return "Expression may cause integer overflow" }

// VerifierError.scala:374.
type PredicateInstanceNoAccessError struct{ verificationErrorCore }

func NewPredicateInstanceNoAccessError(info *SourceVerifierInfo) *PredicateInstanceNoAccessError {
	e := &PredicateInstanceNoAccessError{}
	e.verificationErrorCore = newVerificationErrorCore(e, info)
	return e
}

func (*PredicateInstanceNoAccessError) LocalID() string { return "predicate_instance_no_access_error" }
func (*PredicateInstanceNoAccessError) LocalMessage() string {
	return "Accessing predicate instance might fail"
}
