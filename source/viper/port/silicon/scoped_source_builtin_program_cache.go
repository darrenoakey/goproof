// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Copyright (c) 2011–2019 ETH Zurich.
// Original BuiltinDomainsContributor companion programCache and
// selected actual cache.compute callback, external CHM owner required.
package silicon
import "gobra-direct/viper/silver"
type sourceBuiltinProgramCachePair struct{modified int64;program *silver.Program}
type sourceBuiltinProgramCacheWitness struct{
    self *sourceBuiltinProgramCacheWitness
    module func()(first,known bool)
    cacheClass func()bool
    newCache func()(any,bool)
    knownCache func(any)bool
    urlProtocol func(any)(string,bool)
    urlString func(any)(string,bool)
    fileClass func()bool
    urlToURI func(any)(any,bool)
    fileFromURI func(any)(any,bool)
    fileLastModified func(any)(int64,bool)
    compute func(any,string,func(string,*sourceBuiltinProgramCachePair)(*sourceBuiltinProgramCachePair,bool))(*sourceBuiltinProgramCachePair,bool)
    parse *sourceBuiltinParseProgramEffects
}
func(w *sourceBuiltinProgramCacheWitness)known()bool{return w!=nil&&w.self==w&&w.module!=nil&&w.cacheClass!=nil&&w.newCache!=nil&&w.knownCache!=nil&&w.urlProtocol!=nil&&w.urlString!=nil&&w.fileClass!=nil&&w.urlToURI!=nil&&w.fileFromURI!=nil&&w.fileLastModified!=nil&&w.compute!=nil&&w.parse.known()}
type sourceBuiltinProgramCacheOwner struct{self *sourceBuiltinProgramCacheOwner;witness *sourceBuiltinProgramCacheWitness;cache any}
var sourceBuiltinProgramCacheModuleOwner *sourceBuiltinProgramCacheOwner
func sourceBuiltinProgramCacheModule(w *sourceBuiltinProgramCacheWitness)(*sourceBuiltinProgramCacheOwner,bool){
    if !w.known(){return nil,false}
    first,k:=w.module();if !k{return nil,false}
    if prior:=sourceBuiltinProgramCacheModuleOwner;prior!=nil{return prior,!first&&prior.self==prior&&prior.witness==w&&w.knownCache(prior.cache)}
    // Original first companion initialization eager actual
    // ConcurrentHashMap class/new. Subsequent accesses retain same.
    if !first||!w.cacheClass(){return nil,false}
    cache,k:=w.newCache();if !k||!w.knownCache(cache){return nil,false}
    o:=&sourceBuiltinProgramCacheOwner{witness:w,cache:cache};o.self=o;sourceBuiltinProgramCacheModuleOwner=o;return o,true
}
func sourceBuiltinLastModified(url any,w *sourceBuiltinProgramCacheWitness)(int64,bool){
    // Original url.getProtocol == "file" then File(url.toURI)
    // class demand before nested URI method, then lastModified.
    protocol,k:=w.urlProtocol(url);if !k{return 0,false}
    same,k:=silver.SourceCauseStringEqual(protocol,"file");if !k{return 0,false};if !same{return 0,true}
    if !w.fileClass(){return 0,false}
    uri,k:=w.urlToURI(url);if !k||uri==nil{return 0,false}
    file,k:=w.fileFromURI(uri);if !k||file==nil{return 0,false}
    return w.fileLastModified(file)
}
func sourceBuiltinLoadCachedProgram(o *sourceBuiltinProgramCacheOwner,url any,attach bool)(*silver.Program,bool){
    if o==nil||o.self!=o||!o.witness.known()||sourceBuiltinProgramCacheModuleOwner!=o||url==nil{return nil,false}
    w:=o.witness
    modified,k:=sourceBuiltinLastModified(url,w);if !k{return nil,false}
    // Original programCache receiver before interpolation, actual
    // URL.toString first and Boolean text. Logical key value; actual
    // managed String allocation/identity lives in qualified compute.
    cache:=o.cache;if !w.knownCache(cache){return nil,false}
    name,k:=w.urlString(url);if !k{return nil,false}
    flag:="false";if attach{flag="true"};key:=name+"#"+flag
    result,k:=w.compute(cache,key,func(_ string,cached *sourceBuiltinProgramCachePair)(*sourceBuiltinProgramCachePair,bool){
        if cached!=nil&&cached.modified==modified{
            _,k:=silver.ScopedSourceProgramFieldsOf(cached.program);return cached,k
        }
        program,k:=sourceBuiltinParseProgram(url,attach,w.parse);if !k{return nil,false}
        return &sourceBuiltinProgramCachePair{modified:modified,program:program},true
    });if !k||result==nil{return nil,false}
    _,k=silver.ScopedSourceProgramFieldsOf(result.program);return result.program,k
}
