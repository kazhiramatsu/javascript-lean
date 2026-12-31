import Test262FunctionNameAssignment
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionNameAssignment.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionNameAssignment.lexAll s | return false
  return (FunctionNameAssignment.parse ts).isSome

theorem excluded_indirect : admitted r#"(0,eval)(`x`);"# = false := by kernel_rfl
theorem excluded_with_lexical : admitted r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();let globalVar;"# = false := by kernel_rfl
theorem excluded_side_effect : admitted r#"var fooSymbol=Symbol('foo');var emptySymbol=Symbol('');var undefSymbol=Symbol();var globalVar;var exprs=[['async ()=>{side()}',false],];"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionNameAssignment.Boundary.excluded_indirect
#print axioms JsProof.Test262.FunctionNameAssignment.Boundary.excluded_with_lexical
#print axioms JsProof.Test262.FunctionNameAssignment.Boundary.excluded_side_effect

private def succeeds (reader : JsProof.Test262.Runtime.Tokens → Option Script) (raw : String) :=
  (fragment reader (FunctionMetadata.ascii raw)).isSome

theorem excluded_hidden_hole : succeeds grouped
    "var inParen;(inParen)='${expr}';assert.sameValue(inParen.name,named?'named':'');" = false :=
  by kernel_rfl

theorem excluded_suffix : succeeds grouped
    "var inParen;(inParen)=${expr}();assert.sameValue(inParen.name,named?'named':'');" = false :=
  by kernel_rfl

theorem excluded_edge : succeeds grouped
    "var inParen;(inParen)=p${expr};assert.sameValue(inParen.name,named?'named':'');" = false :=
  by kernel_rfl

theorem excluded_arrow_right : succeeds (conjunction true)
    "var a=true&& ${expr};assert.sameValue(a.name,named?'named':'');" = false :=
  by kernel_rfl

theorem excluded_extra : succeeds variableDecl
    "var varDecl=${expr};assert.sameValue(varDecl.name,named?'named':'varDecl');leak();" = false :=
  by kernel_rfl

theorem excluded_call : succeeds variableDecl
    "var varDecl=${expr()};assert.sameValue(varDecl.name,named?'named':'varDecl');" = false :=
  by kernel_rfl

#print axioms JsProof.Test262.FunctionNameAssignment.Boundary.excluded_hidden_hole
#print axioms JsProof.Test262.FunctionNameAssignment.Boundary.excluded_suffix
#print axioms JsProof.Test262.FunctionNameAssignment.Boundary.excluded_edge
#print axioms JsProof.Test262.FunctionNameAssignment.Boundary.excluded_arrow_right
#print axioms JsProof.Test262.FunctionNameAssignment.Boundary.excluded_extra
#print axioms JsProof.Test262.FunctionNameAssignment.Boundary.excluded_call

end JsProof.Test262.FunctionNameAssignment.Boundary
