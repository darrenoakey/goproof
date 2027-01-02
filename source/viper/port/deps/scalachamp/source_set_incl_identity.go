// Scala 2.13.18 immutable Set.incl and HashSet.incl logical
// result owner retention, not identity inferred from projections.
package scalachamp
func SourceSetInclIdentity[A any](s Set[A],a A)(Set[A],bool,bool){
    var no Set[A]
    if !s.Valid(){return no,false,false}
    result,k:=s.Add(a);if !k{return no,false,false}
    if s.hashed{
        // Original HashSet.incl returns this only when updated root
        // is identical; exact retained logical CHAMP root.
        return result,result.hashed&&s.root==result.root,true
    }
    if result.hashed||len(s.small)!=len(result.small){return result,false,true}
    // Actual compact source incl unchanged branch returns original
    // cell backing (selected positive). Empty incl cannot return empty.
    if len(s.small)==0{return no,false,false}
    return result,&s.small[0]==&result.small[0],true
}
