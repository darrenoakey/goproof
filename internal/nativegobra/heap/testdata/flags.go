package flags

// @ requires acc(flag)
// @ ensures acc(flag) && *flag != old(*flag)
func Toggle(flag *bool) {
	*flag = !*flag
}

// @ requires acc(flag, 1/2)
// @ ensures acc(flag, 1/2) && value == old(*flag)
func Observe(flag *bool) (value bool) {
	return *flag
}

// @ requires dst == alias
// @ requires acc(dst, 1/3) && acc(alias, 2/3)
// @ ensures acc(dst, 1/3) && acc(alias, 2/3) && *alias
func SetWithJoinedPermission(dst, alias *bool) {
	*dst = true
}

// @ requires acc(dst) && acc(other, 1/2)
// @ ensures acc(dst) && acc(other, 1/2) && *dst && *other == old(*other)
func SetAndFrame(dst, other *bool) {
	*dst = true
}

// @ requires probe == nil
// @ ensures !available
func OptionalNilProbe(probe *bool) (available bool) {
	return probe != nil && *probe
}

// @ requires acc(dst, 1/2) && acc(other, 1/2)
// @ ensures acc(dst, 1/2) && acc(other, 1/2)
func MissingWriteFraction(dst, other *bool) {
	*dst = true
}

// @ requires p != nil
// @ ensures value
func MissingReadPermission(p *bool) (value bool) {
	return *p
}

// @ requires p == nil
// @ ensures true
func NilWrite(p *bool) {
	*p = true
}

// @ requires dst == alias
// @ requires acc(dst, 1/3) && acc(alias, 2/3)
// @ ensures acc(dst, 1/3) && acc(alias, 2/3) && *alias == old(*alias)
func IncorrectAliasFrame(dst, alias *bool) {
	*dst = true
}

// @ requires dst == alias
// @ requires acc(dst, 1/2)
// @ ensures acc(dst, 1/2) && acc(alias, 1/2)
func DoubleSpend(dst, alias *bool) {}

// @ requires dst == alias
// @ requires acc(dst) && acc(alias, 1/2)
// @ ensures false
func InconsistentAliasOwnership(dst, alias *bool) {}

// @ requires acc(flag, 1/2)
// @ ensures acc(flag, 1/2) && *flag
func UnprovedInitialValue(flag *bool) {}

// @ requires acc(flag) && *flag
// @ ensures acc(flag) && *flag
func FramedPrecondition(flag *bool) {}

// @ requires acc(first, 1/3) && acc(second, 1/3) && acc(third, 1/3)
// @ requires first == second && second == third
// @ ensures acc(first) && *first
func SetWithThreeFractions(first, second, third *bool) {
	*third = true
}

// @ requires acc(src, 1/2) && acc(dst)
// @ ensures acc(src, 1/2) && acc(dst) && *dst == old(*src)
func CopyFlag(src, dst *bool) {
	*dst = *src
}
