// Direct Scala case-class member accessor translation.
// Source: src/main/scala/viper/gobra/ast/frontend/Ast.scala.
package frontend

func (n *PFunctionDecl) GetArgs() []PParameter                                     { return n.Args.Values() }
func (n *PFunctionDecl) GetResult() *PResult                                       { return n.Result }
func (n *PFunctionDecl) GetSpec() *PFunctionSpec                                   { return n.Spec }
func (n *PFunctionDecl) GetBody() SourceAstOption[*SourceBodyPair] { return n.Body }
func (n *PFunctionDecl) GetID() *PIdnDef                                           { return n.Id }
func (n *PMethodDecl) GetArgs() []PParameter                                       { return n.Args.Values() }
func (n *PMethodDecl) GetResult() *PResult                                         { return n.Result }
func (n *PMethodDecl) GetSpec() *PFunctionSpec                                     { return n.Spec }
func (n *PMethodDecl) GetID() *PIdnDef                                             { return n.Id }
func (n *PMethodDecl) GetBody() SourceAstOption[*SourceBodyPair]   { return n.Body }
func (n *PClosureDecl) GetArgs() []PParameter                                      { return n.Args.Values() }
func (n *PClosureDecl) GetResult() *PResult                                        { return n.Result }
func (n *PClosureDecl) GetSpec() *PFunctionSpec                                    { return n.Spec }
func (n *PClosureDecl) GetBody() SourceAstOption[*SourceBodyPair]  { return n.Body }
func (n *PFieldDecl) GetID() *PIdnDef                                              { return n.Id }
func (n *PEmbeddedDecl) GetID() *PIdnDef                                           { return n.Id }
func (n *PMethodSig) GetArgs() []PParameter                                        { return n.Args.Values() }
func (n *PMethodSig) GetResult() *PResult                                          { return n.Result }
func (n *PMethodSig) GetSpec() *PFunctionSpec                                      { return n.Spec }
func (n *PMethodSig) GetID() *PIdnDef                                              { return n.Id }
func (n *PClosureSpecDecl) GetArgs() []PParameter                                  { return n.Args.Values() }
func (n *PClosureSpecDecl) GetResult() *PResult                                    { return n.Result }
func (n *PClosureSpecDecl) GetSpec() *PFunctionSpec                                { return n.Spec }
func (n *PMPredicateDecl) GetID() *PIdnDef                                         { return n.Id }
func (n *PMPredicateSig) GetID() *PIdnDef                                          { return n.Id }
func (n *PMethodImplementationProof) GetArgs() []PParameter                        { return n.Args.Values() }
func (n *PMethodImplementationProof) GetResult() *PResult                          { return n.Result }
func (n *PMethodImplementationProof) GetBody() SourceAstOption[*SourceBodyPair] {
	return n.Body
}

// Members that the sealed traits of src/main/scala/viper/gobra/ast/frontend/Ast.scala declare.
func (n *PTypeDef) GetLeft() *PIdnDef                         { return n.Left }
func (n *PTypeAlias) GetLeft() *PIdnDef                       { return n.Left }
func (n *PTypeDef) GetRight() PType                           { return n.Right }
func (n *PTypeAlias) GetRight() PType                         { return n.Right }
func (n *PNegation) GetOperand() PExpression                  { return n.Operand }
func (n *PBitNegation) GetOperand() PExpression               { return n.Operand }
func (n *PReference) GetOperand() PExpression                 { return n.Operand }
func (n *PReceive) GetOperand() PExpression                   { return n.Operand }
func (n *PEquals) GetLeft() PExpressionOrType                 { return n.Left }
func (n *PUnequals) GetLeft() PExpressionOrType               { return n.Left }
func (n *PLess) GetLeft() PExpressionOrType                   { return n.Left }
func (n *PAtMost) GetLeft() PExpressionOrType                 { return n.Left }
func (n *PGreater) GetLeft() PExpressionOrType                { return n.Left }
func (n *PAtLeast) GetLeft() PExpressionOrType                { return n.Left }
func (n *PAdd) GetLeft() PExpressionOrType                    { return n.Left }
func (n *PSub) GetLeft() PExpressionOrType                    { return n.Left }
func (n *PBitOr) GetLeft() PExpressionOrType                  { return n.Left }
func (n *PBitXor) GetLeft() PExpressionOrType                 { return n.Left }
func (n *PMul) GetLeft() PExpressionOrType                    { return n.Left }
func (n *PDiv) GetLeft() PExpressionOrType                    { return n.Left }
func (n *PMod) GetLeft() PExpressionOrType                    { return n.Left }
func (n *PShiftLeft) GetLeft() PExpressionOrType              { return n.Left }
func (n *PShiftRight) GetLeft() PExpressionOrType             { return n.Left }
func (n *PBitAnd) GetLeft() PExpressionOrType                 { return n.Left }
func (n *PBitClear) GetLeft() PExpressionOrType               { return n.Left }
func (n *PAnd) GetLeft() PExpressionOrType                    { return n.Left }
func (n *POr) GetLeft() PExpressionOrType                     { return n.Left }
func (n *PEquals) GetRight() PExpressionOrType                { return n.Right }
func (n *PUnequals) GetRight() PExpressionOrType              { return n.Right }
func (n *PLess) GetRight() PExpressionOrType                  { return n.Right }
func (n *PAtMost) GetRight() PExpressionOrType                { return n.Right }
func (n *PGreater) GetRight() PExpressionOrType               { return n.Right }
func (n *PAtLeast) GetRight() PExpressionOrType               { return n.Right }
func (n *PAdd) GetRight() PExpressionOrType                   { return n.Right }
func (n *PSub) GetRight() PExpressionOrType                   { return n.Right }
func (n *PBitOr) GetRight() PExpressionOrType                 { return n.Right }
func (n *PBitXor) GetRight() PExpressionOrType                { return n.Right }
func (n *PMul) GetRight() PExpressionOrType                   { return n.Right }
func (n *PDiv) GetRight() PExpressionOrType                   { return n.Right }
func (n *PMod) GetRight() PExpressionOrType                   { return n.Right }
func (n *PShiftLeft) GetRight() PExpressionOrType             { return n.Right }
func (n *PShiftRight) GetRight() PExpressionOrType            { return n.Right }
func (n *PBitAnd) GetRight() PExpressionOrType                { return n.Right }
func (n *PBitClear) GetRight() PExpressionOrType              { return n.Right }
func (n *PAnd) GetRight() PExpressionOrType                   { return n.Right }
func (n *POr) GetRight() PExpressionOrType                    { return n.Right }
func (n *PGhostEquals) GetLeft() PExpression                  { return n.Left }
func (n *PGhostUnequals) GetLeft() PExpression                { return n.Left }
func (n *PSequenceAppend) GetLeft() PExpression               { return n.Left }
func (n *PElem) GetLeft() PExpression                         { return n.Left }
func (n *PMultiplicity) GetLeft() PExpression                 { return n.Left }
func (n *PSubset) GetLeft() PExpression                       { return n.Left }
func (n *PUnion) GetLeft() PExpression                        { return n.Left }
func (n *PIntersection) GetLeft() PExpression                 { return n.Left }
func (n *PSetMinus) GetLeft() PExpression                     { return n.Left }
func (n *PGhostEquals) GetRight() PExpression                 { return n.Right }
func (n *PGhostUnequals) GetRight() PExpression               { return n.Right }
func (n *PSequenceAppend) GetRight() PExpression              { return n.Right }
func (n *PElem) GetRight() PExpression                        { return n.Right }
func (n *PMultiplicity) GetRight() PExpression                { return n.Right }
func (n *PSubset) GetRight() PExpression                      { return n.Right }
func (n *PUnion) GetRight() PExpression                       { return n.Right }
func (n *PIntersection) GetRight() PExpression                { return n.Right }
func (n *PSetMinus) GetRight() PExpression                    { return n.Right }
func (n *PBiChannelType) GetElem() PType                      { return n.Elem }
func (n *PSendChannelType) GetElem() PType                    { return n.Elem }
func (n *PRecvChannelType) GetElem() PType                    { return n.Elem }
func (n *PMethodReceiveName) GetTyp() *PNamedOperand          { return n.Typ }
func (n *PMethodReceiveActualPointer) GetTyp() *PNamedOperand { return n.Typ }
func (n *PMethodReceiveGhostPointer) GetTyp() *PNamedOperand  { return n.Typ }
func (n *PNamedReceiver) GetTyp() PMethodRecvType             { return n.Typ }
func (n *PUnnamedReceiver) GetTyp() PMethodRecvType           { return n.Typ }
func (n *PEmbeddedName) GetTyp() PUnqualifiedTypeName         { return n.Typ }
func (n *PEmbeddedPointer) GetTyp() PUnqualifiedTypeName      { return n.Typ }
func (n *PExplicitGhostMember) GetActual() PNode              { return n.Actual }
func (n *PExplicitGhostStatement) GetActual() PNode           { return n.Actual }
func (n *PExplicitGhostStructType) GetActual() PNode          { return n.Actual }
func (n *PExplicitGhostParameter) GetActual() PNode           { return n.Actual }
func (n *PExplicitGhostStructClause) GetActual() PNode        { return n.Actual }
func (n *PRequires) GetExp() PExpression                      { return n.Exp }
func (n *PPreserves) GetExp() PExpression                     { return n.Exp }
func (n *PEnsures) GetExp() PExpression                       { return n.Exp }
func (n *PAssertByProof) GetExp() PExpression                 { return n.Exp }
func (n *PAssertByContra) GetExp() PExpression                { return n.Exp }
func (n *PAssertByProof) GetBlock() *PBlock                   { return n.Block }
func (n *PAssertByContra) GetBlock() *PBlock                  { return n.Block }
func (n *PMatchExpCase) GetExp() PExpression                  { return n.Exp }
func (n *PMatchExpDefault) GetExp() PExpression               { return n.Exp }
func (n *PFPredBase) GetID() *PIdnUse                         { return n.Id }
func NewPDottedBase(recvWithId *PDot) *PDottedBase {
	// Ast.scala initializes id, then recv, as eager body vals.
	id := recvWithId.Id
	recv := recvWithId.Base
	return Init(&PDottedBase{RecvWithId: recvWithId, pDottedBaseDerived: pDottedBaseDerived{id: id, recv: recv}})
}
func (n *PDottedBase) GetID() *PIdnUse { return n.id }
func (n *PDottedBase) GetRecv() PExpressionOrType { return n.recv }
func (n *PNamedOperand) GetIdentifier() PUseLikeId            { return n.Id }
func (n *PDot) GetIdentifier() PUseLikeId                     { return n.Id }
