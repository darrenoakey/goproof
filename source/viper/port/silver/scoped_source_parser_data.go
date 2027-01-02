// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// Original FastParser206–258 actual normalized root, ParserData
// local HashSet(file), independent default std HashSet.empty.
package silver
import(
 "reflect"
 "gobra-direct/viper/deps/scalachamp"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/rt"
)
type sourceParserDataOwner struct{
 self *ParserData
 plugins sourceoption.Option[*SilverPluginManager]
 loader FileLoader
 fp *FastParser
 local,std *scalachamp.SourceDistinctSet[*rt.Path]
}
func sourceParserPathOps()(*scalachamp.Ops[*rt.Path],bool){
 return scalachamp.NewOps(rt.SourceCanonicalPathHash,rt.SourceCanonicalPathEqual,func(a,b *rt.Path)(bool,bool){return a==b,a!=nil&&b!=nil})
}
func sourceNewParserData(plugins sourceoption.Option[*SilverPluginManager],loader FileLoader,file *rt.Path,fp *FastParser)(*ParserData,bool){
 if !plugins.Known()||file==nil||!sourceParserLoaderSame(loader,loader){return nil,false}
 if plugins.IsDefined(){if !sourcePluginManagerParserKnown(plugins.Get(),fp){return nil,false}}
 ops,known:=sourceParserPathOps();if !known{return nil,false}
 local,known:=scalachamp.NewSourceSingletonMutableSet(file,ops);if !known{return nil,false}
 stdOps,known:=sourceParserPathOps();if !known{return nil,false}
 std,known:=scalachamp.NewSourceDistinctSet(stdOps);if !known{return nil,false}
 // Source sets remain private; no second native hash table masquerades
 // as them. Native raw local/std access explicitly unavailable.
 x:=&ParserData{plugins:sourcePDelimitedProjection(plugins),loader:loader}
 x.sourceData=&sourceParserDataOwner{x,plugins,loader,fp,local,std}
 return x,true
}
func sourceParserLoaderSame(a,b FileLoader)bool{
    x,y:=reflect.ValueOf(a),reflect.ValueOf(b)
    return x.IsValid()&&y.IsValid()&&x.Kind()==reflect.Pointer&&y.Kind()==reflect.Pointer&&x.Type()==y.Type()&&!x.IsNil()&&!y.IsNil()&&x.Pointer()==y.Pointer()
}
func sourceParserDataFields(x *ParserData)(*sourceParserDataOwner,bool){
 if x==nil||x.sourceData==nil{return nil,false}
 o:=x.sourceData
 if o.self!=x||o.local==nil||o.std==nil||o.local==o.std||x.local!=nil||x.std!=nil||!o.plugins.Known()||x.plugins.IsDefined()!=o.plugins.IsDefined()||o.plugins.IsDefined()&&x.plugins.Get()!=o.plugins.Get()||!sourceParserLoaderSame(x.loader,o.loader){return nil,false}
 // FileLoader callback backing remains held; only exact stable pointer is admitted.
 if o.plugins.IsDefined(){if !sourcePluginManagerParserKnown(o.plugins.Get(),o.fp){return nil,false}}
 return o,true
}
func(b *FastParserBase)sourceParse(s string,f *rt.Path,plugins sourceoption.Option[*SilverPluginManager],loader FileLoader,expandMacros bool)(*PProgram,bool){
 if b==nil||!b.sourceParserMode||f==nil{return nil,false}
 file:=f.ToAbsolutePath().Normalize()
 fp,ok:=b.Self().(*FastParser);if !ok||fp==nil||fp.Base()!=b{return nil,false}
 data,known:=sourceNewParserData(plugins,loader,file,fp);if !known{return nil,false}
 program:=NewRecParser(b,file,data,false).Parses(s)
 if expandMacros{program=MacroExpander.ExpandDefines(program)}
 _,known=sourcePProgramFields(program);return program,known
}
