// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silver
// Qualification only: no original name/type accessor demand precedes
// the selected Silicon translator factory receivers.
func ScopedSourceSiliconTranslationLeafKnown(e Exp)bool{
    if e==nil||!sourcePureFunctionNodeOwned(e){return false}
    switch e.(type){case *TrueLit,*FalseLit,*LocalVar,*Result:return sourcePermissionNodeProductAdmitted(e)}
    return false
}
