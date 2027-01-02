// This Source Code Form is subject to the Mozilla Public License, v. 2.0.
// Owner-neutral projection of the independently retained closed Type product
// admission. Actual GoCall Field/LocalVarDecl keys use their own first-list
// Type; do not manufacture a LocalVar or duplicate a source type domain.
package silver

func SourceLocalVarTypeAdmitted(t Type)bool{
    return sourceLocalVarTypeAdmitted(t,make(map[Type]bool))
}
