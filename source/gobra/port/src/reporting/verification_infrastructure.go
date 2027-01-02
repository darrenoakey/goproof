package reporting

// PackageInfrastructureIssue belongs to the runner, never to VerifierError.
type PackageInfrastructureIssue struct {
	PackageID string
	Cause error
}

// VerificationInfrastructureFailure is a run outcome, not a Gobra rejection.
// Ordinary diagnostics for other packages remain available, in original order.
type VerificationInfrastructureFailure struct {
	Packages []PackageInfrastructureIssue
	Diagnostics []VerifierError
}

func (VerificationInfrastructureFailure) verifierResult() {}
