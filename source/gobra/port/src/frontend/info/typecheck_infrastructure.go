package info

// TypeCheckInfrastructureError is not a source diagnostic. Keep it on the
// existing failed-future path when scoped checking cannot reach a verdict.
type TypeCheckInfrastructureError struct {
	Count int
}

func (*TypeCheckInfrastructureError) Error() string {
	return "type checking could not finish an exact closure proof comparison"
}

// TypeCheckInfrastructureStatus is the optional owner snapshot read after
// Errors has joined the checks. The owner must retain it across memo hits.
type TypeCheckInfrastructureStatus interface {
	TypeCheckInfrastructureFailure() *TypeCheckInfrastructureError
}
