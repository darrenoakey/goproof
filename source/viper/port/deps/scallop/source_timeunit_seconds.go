// OpenJDK21 TimeUnit actual retained singleton accessor, not a new
// enum or ordinal. GPLv2 Classpath exception; physical backing held.
package scallop
type SourceTimeUnit = sourceScallopTimeUnit
func SourceTimeUnitSeconds()*SourceTimeUnit{return sourceScallopTimeUnitsValue().second}
