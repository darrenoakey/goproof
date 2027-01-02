package rt

import "fmt"

// EnumValue is a value of a scala.Enumeration.
type EnumValue struct {
	id    int
	name  string
	owner *Enumeration
}

func (v *EnumValue) Id() int         { return v.id }
func (v *EnumValue) String() string  { return v.name }
func (v *EnumValue) HashCode() int32 { return int32(v.id) }
func (v *EnumValue) Equals(o any) bool {
	w, ok := o.(*EnumValue)
	return ok && v == w
}

// Enumeration is embedded by translated Enumeration objects. Values are created
// in the object's constructor, in source order: e.a = e.NewValue("A").
type Enumeration struct{ values []*EnumValue }

func (e *Enumeration) NewValue(name string) *EnumValue { return e.NewValueId(len(e.values), name) }
func (e *Enumeration) NewValueId(id int, name string) *EnumValue {
	v := &EnumValue{id, name, e}
	e.values = append(e.values, v)
	return v
}

// Values is ordered by id, like Scala's ValueSet.
func (e *Enumeration) Values() []*EnumValue {
	return SortBy(e.values, func(v *EnumValue) int { return v.id })
}
func (e *Enumeration) WithName(s string) *EnumValue {
	for _, v := range e.values {
		if v.name == s {
			return v
		}
	}
	panic(NewNoSuchElementException(fmt.Sprintf("No value found for '%s'", s)))
}
