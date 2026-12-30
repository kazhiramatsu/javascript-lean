import Test262RegExpLineTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLineTable.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpLineTable.lexAll s | return false
  return (RegExpLineTable.parse ts).isSome

theorem excluded_shadow : admitted r#"var cases=["/q\\"];for(var n=0;n<cases.length;n++){var eval=cases[n];assert.throws(SyntaxError,function(){eval(eval).source;});}"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var cases=["/q\\"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){(0,eval)(entry).source;});}"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"var cases=["/q\\"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry)["source"];});}"# = false := by kernel_rfl
theorem excluded_body : admitted r#"var cases=["/q\\"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(cases[n]).source;});}"# = false := by kernel_rfl
theorem excluded_wrong_error : admitted r#"var cases=["/q\\"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(TypeError,function(){eval(entry).source;});}"# = false := by kernel_rfl
theorem excluded_reset : admitted r#"var cases=["/q\\"];for(var n=1;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}"# = false := by kernel_rfl
theorem excluded_operator : admitted r#"var cases=["/q\\"];for(var n=0;n??cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}"# = false := by kernel_rfl
theorem excluded_postfix : admitted r#"var cases=["/q\\"];for(var n=0;n<cases.length;n
++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}"# = false := by kernel_rfl
theorem excluded_overlap : admitted r#"var cases=["/q\\"];for(var n=0;n<cases.length;n++){var cases=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}"# = false := by kernel_rfl
theorem excluded_after : admitted r#"var cases=["/q\\"];for(var n=0;n<cases.length;n++){var entry=cases[n];assert.throws(SyntaxError,function(){eval(entry).source;});}r();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_computed
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_body
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_wrong_error
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_reset
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_operator
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_overlap
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_after

theorem excluded_comment : JsProof.Objects.RegExpTrailing.diagnose [47,47,92] = none := by kernel_rfl
theorem excluded_block_comment : JsProof.Objects.RegExpTrailing.diagnose [47,42,92] = none := by kernel_rfl
theorem excluded_unpaired_bracket : JsProof.Objects.RegExpTrailing.diagnose [47,91,97] = none := by kernel_rfl
theorem excluded_closed : JsProof.Objects.RegExpTrailing.diagnose [47,97,47,92] = none := by kernel_rfl

#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_block_comment
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_unpaired_bracket
#print axioms JsProof.Test262.RegExpLineTable.Boundary.excluded_closed

end JsProof.Test262.RegExpLineTable.Boundary
