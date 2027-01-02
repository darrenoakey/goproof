// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// Original PropertyExpressions: ArgumentAccess, PermissionAccess, ValueAccess.
// Each selected actual case companion precedes its independent argument.
package silicon
import "gobra-direct/viper/silver"

type sourcePropertyAccessOwner struct{
 self any;w *sourcePropertyPlaceholderWitness
 kind string;chunk ChunkPlaceholder
}
func sourcePropertyChunkNative(x ChunkPlaceholder){
 switch a:=x.(type){
 case *ChunkVariable:if a!=nil{sourcePropertyPlaceholderNative(a.sourcePlaceholder)}
 case *This:if a!=nil{sourcePropertyPlaceholderNative(a.sourcePlaceholder)}
 }
}
func sourcePropertyAccessNative(o *sourcePropertyAccessOwner){if o!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"selected PropertyAccess native product held"})}}
func sourcePropertyAccessKnown(x any,w *sourcePropertyPlaceholderWitness)bool{
 if !w.known(){return false}
 var o *sourcePropertyAccessOwner
 var c ChunkPlaceholder
 var kind string
 switch a:=x.(type){
 case *ArgumentAccess:if a==nil{return false};o=a.sourceAccess;c=a.chunk;kind="ArgumentAccess"
 case *PermissionAccess:if a==nil{return false};o=a.sourceAccess;c=a.chunk;kind="PermissionAccess"
 case *ValueAccess:if a==nil{return false};o=a.sourceAccess;c=a.chunk;kind="ValueAccess"
 default:return false
 }
 return o!=nil&&o.self==x&&o.w==w&&o.kind==kind&&o.chunk==c&&sourcePropertyPlaceholderKnown(c,w)
}
func sourcePropertyArgumentAccess(w *sourcePropertyPlaceholderWitness,chunk func()(ChunkPlaceholder,bool))(*ArgumentAccess,bool){
 if !w.known()||chunk==nil||!w.module("ArgumentAccess"){return nil,false}
 c,k:=chunk();if !k||!sourcePropertyPlaceholderKnown(c,w)||!w.class("ArgumentAccess"){return nil,false}
 x:=&ArgumentAccess{chunk:c};x.sourceAccess=&sourcePropertyAccessOwner{self:x,w:w,kind:"ArgumentAccess",chunk:c}
 return x,sourcePropertyAccessKnown(x,w)
}
func sourcePropertyPermissionAccess(w *sourcePropertyPlaceholderWitness,chunk func()(ChunkPlaceholder,bool))(*PermissionAccess,bool){
 if !w.known()||chunk==nil||!w.module("PermissionAccess"){return nil,false}
 c,k:=chunk();if !k||!sourcePropertyPlaceholderKnown(c,w)||!w.class("PermissionAccess"){return nil,false}
 x:=&PermissionAccess{chunk:c};x.sourceAccess=&sourcePropertyAccessOwner{self:x,w:w,kind:"PermissionAccess",chunk:c}
 return x,sourcePropertyAccessKnown(x,w)
}
func sourcePropertyValueAccess(w *sourcePropertyPlaceholderWitness,chunk func()(ChunkPlaceholder,bool))(*ValueAccess,bool){
 if !w.known()||chunk==nil||!w.module("ValueAccess"){return nil,false}
 c,k:=chunk();if !k||!sourcePropertyPlaceholderKnown(c,w)||!w.class("ValueAccess"){return nil,false}
 x:=&ValueAccess{chunk:c};x.sourceAccess=&sourcePropertyAccessOwner{self:x,w:w,kind:"ValueAccess",chunk:c}
 return x,sourcePropertyAccessKnown(x,w)
}
