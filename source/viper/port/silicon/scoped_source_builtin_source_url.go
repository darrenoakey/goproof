// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original BuiltinDomainsContributor same sourceUrl lazy; actual
// File/URI/URL and Class.getResource effects required, no native URL.
package silicon
import "gobra-direct/viper/deps/sourceoption"
type sourceBuiltinURLWitness struct{
    self *sourceBuiltinURLWitness
    fileClass func()bool
    fileNew func(string)(any,bool)
    fileToURI,uriToURL func(any)(any,bool)
    getClass func(BuiltinDomainsContributor)(any,bool)
    getResource func(any,string)(any,bool)
    knownURL func(any)bool
}
func(w *sourceBuiltinURLWitness)known()bool{return w!=nil&&w.self==w&&w.fileClass!=nil&&w.fileNew!=nil&&w.fileToURI!=nil&&w.uriToURL!=nil&&w.getClass!=nil&&w.getResource!=nil&&w.knownURL!=nil}
type sourceBuiltinURLOwner struct{self *sourceBuiltinURLOwner;contributor BuiltinDomainsContributor;witness *sourceBuiltinURLWitness;value any}
func sourceBuiltinSourceURL(x BuiltinDomainsContributor,w *sourceBuiltinURLWitness)(*sourceBuiltinURLOwner,bool){
    if !sourceBuiltinConcreteKnown(x)||!w.known(){return nil,false}
    b:=sourceBuiltinDomainBase(x)
    result,k:=b.sourceUrl.GetQualified(func()(any,bool){
        path,k:=sourceBuiltinConcreteFile(x);if !k{return nil,false}
        // Original Option.map Some creates fresh File then URI then
        // URL; None skips mapping. Option.getOrElse fallback by-name.
        mapped:=sourceoption.None[any]()
        if path.IsDefined(){
            filepath:=path.Get() // actual Option.map callback argument before class
            if !w.fileClass(){return nil,false}
            file,k:=w.fileNew(filepath);if !k||file==nil{return nil,false}
            uri,k:=w.fileToURI(file);if !k||uri==nil{return nil,false}
            u,k:=w.uriToURL(uri);if !k||!w.knownURL(u){return nil,false};mapped=sourceoption.Some(u)
        }
        var url any
        if mapped.IsDefined(){url=mapped.Get()}else{
            // Actual getClass receiver before independent default
            // sourceResource lazy getter and actual getResource.
            cls,k:=w.getClass(x);if !k||cls==nil{return nil,false}
            resource,k:=sourceBuiltinConcreteResource(x);if !k{return nil,false}
            url,k=w.getResource(cls,resource);if !k||!w.knownURL(url){return nil,false}
        }
        o:=&sourceBuiltinURLOwner{contributor:x,witness:w,value:url};o.self=o;return o,true
    },func(v any)bool{q,k:=v.(*sourceBuiltinURLOwner);return k&&q!=nil&&q.self==q&&q.contributor==x&&q.witness==w&&w.knownURL(q.value)})
    if !k{return nil,false}
    o,yes:=result.(*sourceBuiltinURLOwner);return o,yes&&o!=nil&&o.self==o&&o.contributor==x&&o.witness==w
}
