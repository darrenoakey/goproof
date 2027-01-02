// Scope-carrying frontend AbstractType partial functions. Existing translator
// BuiltInEncoding is unrelated and is not changed by this source tranche.
package implementation

import (
	ast "gobra-direct/ast/frontend"
	st "gobra-direct/frontend/info/base"
	"gobra-direct/frontend/sourcebase"
	"gobra-direct/util"
)

type scopedAbstractRules struct {
	check func(*sourcebase.AttributeScope,[]st.Type) bool
	body func(*sourcebase.AttributeScope,[]st.Type) *st.FunctionT
    sourceBody func(*sourcebase.AttributeScope,st.ScopedSourceFrontendTypeVector) *st.FunctionT
	messages func(*sourcebase.AttributeScope,ast.PNode,[]st.Type) []sourcebase.Message
    sourceMessages func(*sourcebase.AttributeScope,ast.PNode,st.ScopedSourceFrontendTypeVector)[]sourcebase.Message
}
func (r *scopedAbstractRules) IsDefinedAtIn(s *sourcebase.AttributeScope,args []st.Type) bool {
	return r.check(s,args)
}
func (r *scopedAbstractRules) ApplyIn(s *sourcebase.AttributeScope,args []st.Type) (*st.FunctionT,bool) {
	if !r.IsDefinedAtIn(s,args) { return nil,false }
	return r.body(s,args),true
}
// Adapter entries are only for independent callers after complete migration.
// Nested TypeInfo calls use IsDefinedAtIn / ApplyIn / MessagesIn explicitly.
func (r *scopedAbstractRules) IsDefinedAt(args []st.Type) bool { return r.IsDefinedAtIn(sourcebase.NewAttributeScope(),args) }
func (r *scopedAbstractRules) Lift() func([]st.Type) (*st.FunctionT,bool) {
	return func(args []st.Type) (*st.FunctionT,bool) { return r.ApplyIn(sourcebase.NewAttributeScope(),args) }
}
func (r *scopedAbstractRules) MessagesIn(s *sourcebase.AttributeScope,n ast.PNode,args []st.Type) []sourcebase.Message {
	return r.messages(s,n,args)
}
func(r *scopedAbstractRules)SourceMessagesIn(s *sourcebase.AttributeScope,n ast.PNode,args st.ScopedSourceFrontendTypeVector)[]sourcebase.Message{
    if r==nil||r.sourceMessages==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual AbstractType source messages"})}
    return r.sourceMessages(s,n,args)
}
func scopedAbstractRuleOf(t *st.AbstractType) *scopedAbstractRules {
	r,ok:=t.Typing().(*scopedAbstractRules)
	if !ok { util.Violation("AbstractType typing was not produced by the scoped owner") }
	return r
}
func newScopedAbstract(r *scopedAbstractRules) *st.AbstractType {
	return st.NewAbstractTypeWithFreshScopedTyping(func(n ast.PNode,args []st.Type) []sourcebase.Message {
		return r.MessagesIn(sourcebase.NewAttributeScope(),n,args)
	},r)
}
func scopedAbstractApplyIn(s *sourcebase.AttributeScope,t *st.AbstractType,args []st.Type) (*st.FunctionT,bool) {
	r:=scopedAbstractRuleOf(t)
	if !r.IsDefinedAtIn(s,args) { return nil,false }
	// Pinned TypeInfo first tests isDefinedAt then applies the partial
	// function; its pattern guards (e.g. copy) are entered on both calls.
	found,ok:=r.ApplyIn(s,args)
	if !ok { panic("scala.MatchError: "+builtInMemberVectorString(args)) }
	return found,true
}
// Original ExprTyping checks isDefinedAt and then applies the
// partial function with that same actual source Vector. Both original
// guard demands remain; the selected body receives the retained owner.
func scopedSourceAbstractApplyIn(s *sourcebase.AttributeScope,t *st.AbstractType,args st.ScopedSourceFrontendTypeVector)(*st.FunctionT,bool){
    r:=scopedAbstractRuleOf(t)
    values:=args.ScopedSourceValues()
    if !r.IsDefinedAtIn(s,values){return nil,false}
    if !r.IsDefinedAtIn(s,values){panic("scala.MatchError: "+builtInMemberVectorString(values))}
    if r.sourceBody==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual AbstractType source body"})}
    return r.sourceBody(s,args),true
}

// The receiver expression in the original isDefinedAt(Vector(recvType))
// and typing(Vector(recvType)) constructs two distinct literal vectors.
func scopedSourceAbstractApplyReceiverIn(s *sourcebase.AttributeScope,t *st.AbstractType,recv st.Type)(*st.FunctionT,bool){
    r:=scopedAbstractRuleOf(t)
    first:=st.ScopedSourceTypeVector1(recv)
    if !r.IsDefinedAtIn(s,first.ScopedSourceValues()){return nil,false}
    second:=st.ScopedSourceTypeVector1(recv)
    values:=second.ScopedSourceValues()
    if !r.IsDefinedAtIn(s,values){panic("scala.MatchError: "+builtInMemberVectorString(values))}
    if r.sourceBody==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual AbstractType receiver source body"})}
    return r.sourceBody(s,second),true
}

type scopedBuiltInTyping struct {
	bounds util.TypeBounds
    sourceInt func()st.Type
	underlying sourcebase.ScopedEval[st.Type,st.Type]
	identical scopedBinaryTypes
	assignable func(*sourcebase.AttributeScope,st.Type,st.Type,bool) bool
	mayInit sourcebase.ScopedEval[ast.PNode,bool]
}
func (t *scopedBuiltInTyping) IntType() st.Type {
    if t.sourceInt==nil{panic(scopedReceiverCollectionUnavailable{stage:"actual ExprTyping.INT_TYPE owner"})}
    return t.sourceInt()
}
func (t *scopedBuiltInTyping) IsDefinedAtIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag,args []st.Type) bool {
	return scopedAbstractRuleOf(t.abstractIn(s,tag)).IsDefinedAtIn(s,args)
}
func (t *scopedBuiltInTyping) TypeIn(s *sourcebase.AttributeScope,tag st.BuiltInMemberTag) st.Type {
	return t.abstractIn(s,tag)
}
