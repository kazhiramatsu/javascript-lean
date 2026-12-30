import Test262StringPaddingLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPaddingLoop.Boundary

private def admitted (s : String) : Bool := (StringPaddingLoop.line s).isSome

theorem excluded_proxy : admitted r#"if(p === Symbol.match || p === "toString") return;"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"if(x==="valueOf")return () = > 2;"# = false := by kernel_rfl
theorem excluded_index : admitted r#"out+=word[i%other.size];"# = false := by kernel_rfl
theorem excluded_division : admitted r#"out+=word[i/word.length];"# = false := by kernel_rfl
theorem excluded_condition : admitted r#"for(let n=0; n<999; j++){"# = false := by kernel_rfl
theorem excluded_operator : admitted r#"out + = word[i%word.length];"# = false := by kernel_rfl
theorem excluded_compare : admitted r#"assert.sameValue(acc+'q','q'.padEnd(1+i,x));"# = false := by kernel_rfl
theorem excluded_side : admitted r#"assert.sameValue(1,String.prototype.trim.length)"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPaddingLoop.Boundary.excluded_proxy
#print axioms JsProof.Test262.StringPaddingLoop.Boundary.excluded_arrow
#print axioms JsProof.Test262.StringPaddingLoop.Boundary.excluded_index
#print axioms JsProof.Test262.StringPaddingLoop.Boundary.excluded_division
#print axioms JsProof.Test262.StringPaddingLoop.Boundary.excluded_condition
#print axioms JsProof.Test262.StringPaddingLoop.Boundary.excluded_operator
#print axioms JsProof.Test262.StringPaddingLoop.Boundary.excluded_compare
#print axioms JsProof.Test262.StringPaddingLoop.Boundary.excluded_side

end JsProof.Test262.StringPaddingLoop.Boundary
