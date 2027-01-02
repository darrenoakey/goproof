// This Source Code Form is subject to Mozilla Public License, v. 2.0.
// https://mozilla.org/MPL/2.0/.
// Copyright (c) 2011-2022 ETH Zurich.
// Original SmtlibNameGenerator.scala selected source sanitizer.
package silicon
import("strings";"unicode/utf8";"unicode/utf16";"gobra-direct/viper/deps/scalachamp";"gobra-direct/viper/deps/scalavalue";"gobra-direct/viper/silver")
type sourceSanitizerRegex struct{self *sourceSanitizerRegex;findFirstIn func(uint16)(bool,bool)}
func(r *sourceSanitizerRegex)known()bool{return r!=nil&&r.self==r&&r.findFirstIn!=nil}
type sourceSanitizerEffects struct{self *sourceSanitizerEffects;compile func(string)(*sourceSanitizerRegex,bool)}
func(w *sourceSanitizerEffects)known()bool{return w!=nil&&w.self==w&&w.compile!=nil}
type sourceSanitizerOwner struct{
 self *SmtlibNameSanitizer;effects *sourceSanitizerEffects;fallback,saveChars string
 substitutions scalachamp.Map[uint16,uint16];reserved scalachamp.Set[string]
 first,other *sourceSanitizerRegex
}
func sourceNewSmtlibNameSanitizer(w *sourceSanitizerEffects)(*SmtlibNameSanitizer,bool){
 if !w.known(){return nil,false};x:=&SmtlibNameSanitizer{};x.InitSelf(x);x.fallback="_"
 // Original unqualified immutable Map from Predef in dotted decider
 // package. Actual Char boxed equality/hash and compact builder promotion.
 charEqual:=func(a,b uint16)(bool,bool){return a==b,true}
 keys,k:=scalachamp.NewOps(func(a uint16)(uint32,bool){return uint32(a),true},charEqual,func(a,b uint16)(bool,bool){return false,a!=b});if !k{return nil,false}
 ops,k:=scalachamp.NewMapOps(keys,func(a,b uint16)(bool,bool){return false,a!=b});if !k{return nil,false}
 b,k:=scalachamp.NewMapBuilder(ops,scalachamp.SmallMapFactory);if !k{return nil,false}
 // Original actual six tuple varargs, insertion then source values view.
 for _,pair:=range [][2]uint16{{'#','%'},{'[','<'},{']','>'},{':','_'},{',','~'},{' ','_'}}{if !b.Add(pair[0],pair[1]){return nil,false}}
 substitutions:=b.Result()
 var save strings.Builder;save.WriteString(x.fallback+"_$$@a-zA-Z")
 it,k:=scalachamp.NewSourceMapValueIterator(substitutions);if !k{return nil,false}
 for{more,k:=it.HasNext();if !k{return nil,false};if !more{break};v,k:=it.Next();if !k{return nil,false};save.WriteRune(rune(v))}
 x.saveChars=save.String()
 first,k:=w.compile("["+x.saveChars+"]");if !k||!first.known(){return nil,false}
 other,k:=w.compile("[0-9."+x.saveChars+"]");if !k||!other.known(){return nil,false}
 // Original immutable Set literal arguments, exact ordered spelling and
 // duplicates preserved through actual source SetBuilder promotion.
 equal:=silver.SourceCauseStringEqual
 stringOps,k:=scalachamp.NewOps(scalavalue.ScalaUTF16StringHash,equal,func(a,b string)(bool,bool){return false,a!=b});if !k{return nil,false}
 reservedBuilder,k:=scalachamp.NewBuilder(stringOps,scalachamp.SetFactory);if !k{return nil,false}
 for _,name:=range []string{"Bool","continued-execution","error","false","immediate-exit","incomplete","logic","memout","sat","success","theory","true","unknown","unsupported","unsat","all-statistics","assertion-stack-levels","authors","category","chainable","definition","diagnostic-output-channel","error-behavior","extensions","funs","funs-description","global-declarations","interactive-mode","language","left-assoc","license","name","named","notes","pattern","print-success","produce-assignments","produce-models","produce-proofs","produce-unsat-assumptions","produce-unsat-cores","random-seed","reason-unknown","regular-output-channel","reproducible-resource-limit","right-assoc","smt-lib-version","sorts","sorts-description","source","status","theories","values","verbosity","version","!","_","as","BINARY","DECIMAL","exists","HEXADECIMAL","forall","let","match","NUMERAL","par","STRING","assert","check-sat","check-sat-assuming","declare-const","declare-datatype","declare-datatypes","declare-fun","declare-sort","define-fun","define-fun-rec","define-sort","echo","exit","get-assertions","get-assignment","get-info","get-model","get-option","get-proof","get-unsat-assumptions","get-unsat-core","get-value","pop","push","reset","reset-assertions","set-info","set-logic","set-option","Bool","true","false","not","and","or","xor","ite","implies","iff","distinct","equiv","Int","div","mod","abs","Real","Array","select","store","BitVec","concat","extract","bvnot","bvneg","bvand","bvor","bvadd","bvmul","bvudiv","bvurem","bvshl","bvlshr","bvult","div","rem","bv2nat","nat2bv","to_real","to_int","is_int","to_real","to_int","is_int","String","str.len","str.substr","str.indexof","str.indexof","str.at","str.contains","str.prefixof","str.suffixof","str.replace","str.to.int","int.to.str","Seq","seq.unit","seq.empty","seq.len","seq.extract","seq.indexof","seq.at","seq.contains","seq.prefixof","seq.suffixof","seq.replace","RegEx","str.to.re","str.in.re","re.allchar","re.nostr","re.range","re.opt","re.loop","re.union","re.inter","seq.to.re","seq.in.re","re.all","re.empty","min","List","const","exp","sin","cos","tan","csc","sec","cot","arcsin","arccos","arctan","arccsc","arcsec","arccot","sqrt","block-model","block-model-values","declare-codatatypes","define-const","define-funs-rec","get-abduct","get-abduct-next","get-interpolant","get-qe","get-qe-disjunct","assume","check-synth","constraint","declare-var","inv-constraint","synth-fun","synth-inv","declare-pool","Bag","FloatingPoint","Float[0-9]+","RegLan","RoundingMode","Set","Tuple","repeat","zero_extend","sign_extend","rotate_left","rotate_right","bvnand","bvnor","bvxor","bvxnor","bvcomp","bvsub","bvsdiv","bvsrem","bvsmod","bvashr","bvule","bvugt","bvuge","bvslt","bvsle","bvsgt","bvsge","tuple","tuple.project","tuple.select","tuple.update","RNE","RNA","RTP","RTN","RTZ","fp","NaN","fp.abs","fp.neg","fp.add","fp.sub","fp.mul","fp.div","fp.fma","fp.sqrt","fp.rem","fp.roundToIntegral","fp.min","fp.max","fp.leq","fp.lt","fp.geq","fp.gt","fp.eq","fp.isNormal","fp.isSubnormal","fp.isZero","fp.isInfinite","fp.isNaN","fp.isNegative","fp.isPositive","to_fp","to_fp_unsigned","fp.to_ubv","fp.to_sbv","fp.to_real","+oo","-oo","+zero","-zero","divisible","iand","int2bv","sep.emp","pto","sep","wand","sep.nil","set.union","set.minus","set.member","set.subset","set.empty","set.singleton","set.card","set.insert","set.complement","set.universe","rel.transpose","rel.tclosure","rel.join","rel.product","set.inter","char","str.++","str.<","str.<=","str.to_re","str.in_re","re.none","re.++","re.*","str.<=","str.replace_all","str.replace_re","str.replace_re_all","re.comp","re.diff","re.+","re.^","str.is_digit","str.to_code","str.from_code","str.to_int","str.from_int","seq.++","seq.update","seq.rev","seq.replace_all","seq.nth","witness"}{if !reservedBuilder.Add(name){return nil,false}}
 reserved:=reservedBuilder.Result();x.sourceSanitizer=&sourceSanitizerOwner{x,w,x.fallback,x.saveChars,substitutions,reserved,first,other};return x,true
}
func sourceSanitizerKnown(x *SmtlibNameSanitizer)bool{
 if x==nil||x.sourceSanitizer==nil||x.Self()!=x{return false};o:=x.sourceSanitizer
 return o.self==x&&o.effects.known()&&o.fallback==x.fallback&&o.fallback=="_"&&o.saveChars==x.saveChars&&o.substitutions.Valid()&&o.substitutions.Len()==6&&o.first.known()&&o.other.known()&&o.reserved.Valid()
}
func(x *SmtlibNameSanitizer)requireOrdinarySanitizer(){if x.sourceSanitizer!=nil{panic(silver.SourceAnnotationInfoUnavailable{Stage:"source SmtlibNameSanitizer native collection/regex held"})}}
func sourceSanitizeName(x *SmtlibNameSanitizer,name string)(string,bool){
 if !sourceSanitizerKnown(x)||name==""||!utf8.ValidString(name){return "",false};o:=x.sourceSanitizer
 // Original builder then first Char and exact Regex.findFirstIn(c.toString).
 var builder strings.Builder;units:=utf16.Encode([]rune(name));if len(units)==0{return "",false}
 handle:=func(c uint16,pattern *sourceSanitizerRegex)bool{
  matched,k:=pattern.findFirstIn(c);if !k{return false}
  if matched{if c>=128{return false};builder.WriteByte(byte(c));return true}
  value,found,k:=o.substitutions.Get(c);if !k{return false};if found{builder.WriteRune(rune(value))}else{builder.WriteString(o.fallback)};return true
 }
 if !handle(units[0],o.first){return "",false};for _,c:=range units[1:]{if !handle(c,o.other){return "",false}}
 // Original repeated builder.result(), reservedNames.contains and
 // fallback append, independently final builder.result().
 for{contained,k:=o.reserved.Contains(builder.String());if !k{return "",false};if !contained{break};builder.WriteString(o.fallback)}
 return builder.String(),true
}
