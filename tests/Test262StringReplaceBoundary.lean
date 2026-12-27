import Test262StringReplace
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplace.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem mutable : accepted "const x='';x='xx'.replaceAll('x','a');assert.sameValue(x,'aa');" = false := by kernel_rfl

theorem unbound : accepted "assert.sameValue(missing.replace('a','b'),'c');" = false := by kernel_rfl

theorem shadow : accepted "var assert='a';assert.sameValue(assert.replace('a','b'),'b');" = false := by kernel_rfl

theorem different : accepted "var s='a';var t=s.replaceAll('a','b');assert.sameValue(s,'b');" = false := by kernel_rfl

theorem reg_exp : accepted "assert.sameValue('x'.replaceAll(/x/g,'y'),'y');" = false := by kernel_rfl

theorem hook : accepted "assert.sameValue('x'.replaceAll({[Symbol.replace](){return 'z';}},'a'),'z');" = false := by kernel_rfl

theorem dynamic : accepted "assert.sameValue('x'.replace('x',function(){return 'q';}),'q');" = false := by kernel_rfl

theorem extra : accepted "assert.sameValue('x'.replace('x','b',foo()),'b');" = false := by kernel_rfl

theorem side : accepted "assert.sameValue('a'.replace('x','b'),'a',called());" = false := by kernel_rfl

theorem trailing : accepted "assert.sameValue('x'.replaceAll('x','t'),'t');unread();" = false := by kernel_rfl

theorem no_break : accepted "var s='x'.replace('y','t') assert.sameValue(s,'x');" = false := by kernel_rfl

end JsProof.Test262.StringReplace.Boundary

#print axioms JsProof.Test262.StringReplace.Boundary.mutable
#print axioms JsProof.Test262.StringReplace.Boundary.unbound
#print axioms JsProof.Test262.StringReplace.Boundary.shadow
#print axioms JsProof.Test262.StringReplace.Boundary.different
#print axioms JsProof.Test262.StringReplace.Boundary.reg_exp
#print axioms JsProof.Test262.StringReplace.Boundary.hook
#print axioms JsProof.Test262.StringReplace.Boundary.dynamic
#print axioms JsProof.Test262.StringReplace.Boundary.extra
#print axioms JsProof.Test262.StringReplace.Boundary.side
#print axioms JsProof.Test262.StringReplace.Boundary.trailing
#print axioms JsProof.Test262.StringReplace.Boundary.no_break
