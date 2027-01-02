// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silver
func ScopedSourceSiliconMagicWandExists(program *Program)(bool,bool){
 if _,k:=ScopedSourceProgramFieldsOf(program);!k{return false,false}
 // Original existsDefined probes PF only; no body application.
 return sourceForPermExists(program,func(n Node)bool{_,match:=n.(*MagicWand);return match},make(map[Node]bool))
}
