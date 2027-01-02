// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// http://mozilla.org/MPL/2.0/.
// TerminationDomainTransformer.scala66–89 actual parseVpr Either and
// map/combine with retained primary Program List fields.
package transformers
import(
 "gobra-direct/backend"
 "gobra-direct/util"
 "gobra-direct/viper/deps/sourceoption"
 "gobra-direct/viper/deps/sourcewriterlist"
 "gobra-direct/viper/silver"
)
type sourceTerminationLeft struct{errors sourcewriterlist.List[silver.AbstractError]}
type sourceTerminationRight[A any] struct{value A}
type sourceTerminationEither[A any] struct{left *sourceTerminationLeft;right *sourceTerminationRight[A]}
func sourceTerminationEitherMap[A,B any](v sourceTerminationEither[A],f func(A)(B,bool))(sourceTerminationEither[B],bool){
 var no sourceTerminationEither[B]
 if (v.left==nil)==(v.right==nil){return no,false}
 // Original Either.map returns same Left case class. Right invokes
 // function, then fresh Right case class of new result.
 if v.left!=nil{return sourceTerminationEither[B]{left:v.left},v.left.errors.Known()}
 result,k:=f(v.right.value);if !k{return no,false}
 return sourceTerminationEither[B]{right:&sourceTerminationRight[B]{result}},true
}
func sourceTerminationParseVpr(program string)(sourceTerminationEither[*silver.Program],bool){
 var no sourceTerminationEither[*silver.Program]
 frontend:=NewScopedSourceStringViperAstProvider(program,silver.NoopReporter)
 // Original execute() independently evaluates the default empty Seq
 // and None loader before the actual override's args concatenation.
 frontend.executeScopedSource(sourcewriterlist.Nil[string](),sourceoption.None[silver.FileLoader]())
 errors,k:=frontend.ScopedSourceFrontendErrors();if !k{return no,false}
 if errors.IsEmpty(){
    p,k:=frontend.ScopedSourceFrontendTranslationResult();if !k{return no,false}
    return sourceTerminationEither[*silver.Program]{right:&sourceTerminationRight[*silver.Program]{p}},true
 }
 // Original independent second getter for Left(frontend.errors).
 errors,k=frontend.ScopedSourceFrontendErrors();if !k{return no,false}
 return sourceTerminationEither[*silver.Program]{left:&sourceTerminationLeft{errors}},true
}
func sourceTerminationCombine(task backend.BackendVerifierTask,other *silver.Program)(*backend.BackendVerifierTask,bool){
 prog:=task.Program
 a,k:=silver.ScopedSourceProgramFieldsOf(prog);if !k{return nil,false}
 b,k:=silver.ScopedSourceProgramFieldsOf(other);if !k{return nil,false}
 // Original separate six List concat arguments before second list
 // Pos/Info/ErrT and new Program eager declarations/members.
 f:=silver.ScopedSourceProgramFields{
    Domains:sourcewriterlist.Concat(a.Domains,b.Domains),
    Fields:sourcewriterlist.Concat(a.Fields,b.Fields),
    Functions:sourcewriterlist.Concat(a.Functions,b.Functions),
    Predicates:sourcewriterlist.Concat(a.Predicates,b.Predicates),
    Methods:sourcewriterlist.Concat(a.Methods,b.Methods),
    Extensions:sourcewriterlist.Concat(a.Extensions,b.Extensions),
 }
 p,k:=silver.NewScopedSourceProgram(f,prog.Pos(),prog.Info(),prog.ErrT());if !k{return nil,false}
 // Original task.copy(program=newProg), existing backtrack value
 // retained (native task/backtrack storage remains held).
 return &backend.BackendVerifierTask{Program:p,Backtrack:task.Backtrack},true
}
func(x *TerminationDomainTransformer)sourceTerminationParseCombine(task backend.BackendVerifierTask,program string)util.Either[[]silver.AbstractError,backend.BackendVerifierTask]{
 parsed,k:=sourceTerminationParseVpr(program);if !k{panic(scopedSourceMeasureDistinctUnavailable{})}
 result,k:=sourceTerminationEitherMap(parsed,func(p *silver.Program)(*backend.BackendVerifierTask,bool){return sourceTerminationCombine(task,p)})
 if !k{panic(scopedSourceMeasureDistinctUnavailable{})}
 // Existing native public transformer Either projection only.
 if result.left!=nil{return util.Either[[]silver.AbstractError,backend.BackendVerifierTask]{IsLeft:true,Left:result.left.errors.Values()}}
 return util.Either[[]silver.AbstractError,backend.BackendVerifierTask]{Right:*result.right.value}
}
