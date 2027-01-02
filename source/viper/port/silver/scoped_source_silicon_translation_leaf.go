// This Source Code Form is subject to Mozilla Public License, v. 2.0.
package silver
// Qualification only: no original name/type accessor demand precedes
// the selected Silicon translator factory receivers.
func ScopedSourceSiliconTranslationLeafKnown(e Exp)bool{
    if e==nil||!sourcePureFunctionNodeOwned(e){return false}
    switch e.(type){case *TrueLit,*FalseLit,*LocalVar,*Result:return sourcePermissionNodeProductAdmitted(e)}
    return false
}

// Technical qualification of a selected ordinary local Boolean variable,
// no additional original name/type getter or inferred native value.
func ScopedSourceSiliconBooleanLocalKnown(e Exp)bool{
 x,k:=e.(*LocalVar);return k&&SourceLocalVarAdmitted(x)&&ScopedSourceSiliconTranslationLeafKnown(e)&&x.typ==Bool
}

// Selected Boolean Result, with the actual retained source Result owner;
// no new original typ getter for the wildcard extractor.
func ScopedSourceSiliconBooleanResultKnown(e Exp)bool{
 x,k:=e.(*Result);return k&&ScopedSourceFunctionResultKnown(x)&&ScopedSourceSiliconTranslationLeafKnown(e)&&x.typ==Bool
}
