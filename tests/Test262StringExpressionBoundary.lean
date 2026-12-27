import Test262StringExpression
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringExpression.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem precedence : accepted "assert.sameValue('x'+'y'.trim(),'xy');" = false := by kernel_rfl

theorem arithmetic : accepted "assert.sameValue(('x'+1).trim(),'x1');" = false := by kernel_rfl

theorem unknown : accepted "assert.sameValue((t+'x').trim(),'x');" = false := by kernel_rfl

theorem redeclaration : accepted "var q='x';var q='y';assert.sameValue(q.trim(),'y');" = false := by kernel_rfl

theorem self : accepted "const q=q+'x';assert.sameValue(q.trim(),'x');" = false := by kernel_rfl

theorem alias : accepted "var f=String.prototype.trim;assert.sameValue(f(' x'),'x');" = false := by kernel_rfl

theorem invoke : accepted "assert.sameValue('a'.substring(0,1).trim('x'),'a');" = false := by kernel_rfl

theorem side_effect : accepted "var x='q';assert.sameValue(x.slice(x=0).trim(),'q');" = false := by kernel_rfl

theorem invalid_plus : accepted "assert.sameValue(('Q'++'Z').trim(),'QZ');" = false := by kernel_rfl

theorem pointer : accepted "var x=\"語\";assert.sameValue(x.trim(),x);doSomething();" = false := by kernel_rfl

theorem truncated : accepted "assert.sameValue(\"\\uD0\".trim(),\"bad\");" = false := by kernel_rfl

theorem mixed : accepted "var x='';assert.sameValue((x+null).trim(),'null');" = false := by kernel_rfl

end JsProof.Test262.StringExpression.Boundary

#print axioms JsProof.Test262.StringExpression.Boundary.precedence
#print axioms JsProof.Test262.StringExpression.Boundary.arithmetic
#print axioms JsProof.Test262.StringExpression.Boundary.unknown
#print axioms JsProof.Test262.StringExpression.Boundary.redeclaration
#print axioms JsProof.Test262.StringExpression.Boundary.self
#print axioms JsProof.Test262.StringExpression.Boundary.alias
#print axioms JsProof.Test262.StringExpression.Boundary.invoke
#print axioms JsProof.Test262.StringExpression.Boundary.side_effect
#print axioms JsProof.Test262.StringExpression.Boundary.invalid_plus
#print axioms JsProof.Test262.StringExpression.Boundary.pointer
#print axioms JsProof.Test262.StringExpression.Boundary.truncated
#print axioms JsProof.Test262.StringExpression.Boundary.mixed
