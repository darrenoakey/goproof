// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silver
func ScopedSourceSiliconBackendTypeVisit(program *Program,visit func(*BackendType)bool)bool{
 if _,k:=ScopedSourceProgramFieldsOf(program);!k||visit==nil{return false}
 return sourceProgramPreorder(program,func(n Node)bool{
  if _,match:=n.(*BackendType);!match{return true}
  typ,k:=n.(*BackendType);if !k||!sourceBackendTypeKnown(typ){return false};return visit(typ)
 },make(map[Node]bool))
}
