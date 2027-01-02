// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original SilverPluginManager apply(None), constructor and foldWithError
// on actual Seq() selected noPluginsManager; nonempty reflection held.
package silver
import(
 "gobra-direct/viper/deps/logging"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
)
type sourceEmptyPluginManagerOwner struct{
 self *SilverPluginManager
 plugins sourcewriterlist.List[SilverPlugin]
 errors sourcewriterlist.List[AbstractError]
}
func sourceNewEmptyPluginManager(arg sourceoption.Option[string],_ Reporter,_ *logging.Logger,_ SilFrontendConfig,fp *FastParser)*SilverPluginManager{
 return sourceNewEmptyPluginManagerCore(arg,fp)
}
// Same original None branch ignores the curried source config argument.
// Retain its actual source type rather than pass a fabricated native nil.
func sourceNewEmptyPluginManagerForConfig(arg sourceoption.Option[string],_ Reporter,_ *logging.Logger,_ *sourceSilFrontendConfig,fp *FastParser)*SilverPluginManager{
 return sourceNewEmptyPluginManagerCore(arg,fp)
}
func sourceNewEmptyPluginManagerCore(arg sourceoption.Option[string],fp *FastParser)*SilverPluginManager{
 if !arg.Known()||!arg.IsEmpty()||fp==nil||!fp.sourceParserMode{panic(SourceAnnotationInfoUnavailable{Stage:"actual source noPluginsManager None"})}
 plugins:=sourcewriterlist.Nil[SilverPlugin]()
 errors:=sourcewriterlist.Nil[AbstractError]()
 x:=NewSilverPluginManager(plugins.Values())
 x._errors=errors.Values()
 x.sourceEmpty=&sourceEmptyPluginManagerOwner{x,plugins,errors}
 return x
}
func sourceEmptyPluginManagerFields(x *SilverPluginManager)(*sourceEmptyPluginManagerOwner,bool){
 if x==nil||x.sourceEmpty==nil{return nil,false}
 o:=x.sourceEmpty
 return o,o.self==x&&o.plugins.Known()&&o.plugins.IsEmpty()&&o.errors.Known()&&o.errors.IsEmpty()&&len(x.plugins)==0&&len(x._errors)==0
}
func sourceEmptyPluginFold[T any](x *SilverPluginManager,start T)(sourceoption.Option[T],bool){
 if _,known:=sourceEmptyPluginManagerFields(x);!known{return sourceoption.Option[T]{},false}
 // Original plugins.foldLeft[Option[T]](Some(start)): canonical
 // Nil receiver, zero callbacks, returns the actual fresh Some.
 return sourceoption.Some(start),true
}
