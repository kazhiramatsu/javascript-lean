import Test262RegExpReparse
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReparse.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpReparse.lexAll s | return false
  return (RegExpReparse.parse ts).isSome

theorem excluded_existing_unicode : admitted r#"assert.throws(SyntaxError,()=>new RegExp(/\-/u,"u"));"# = false := by kernel_rfl
theorem excluded_plain : admitted r#"assert.throws(SyntaxError,()=>new RegExp(/x/,"u"));"# = false := by kernel_rfl
theorem excluded_unsupported : admitted r#"assert.throws(SyntaxError,()=>new RegExp(/[a-]/,"u"));"# = false := by kernel_rfl
theorem excluded_non_unicode : admitted r#"assert.throws(SyntaxError,()=>new RegExp(/\-/ig,"i"));"# = false := by kernel_rfl
theorem excluded_hidden : admitted r#"assert.throws(SyntaxError,()=>new make(/\-/ig,"u"));"# = false := by kernel_rfl
theorem excluded_bad_class : admitted r#"assert.throws(RangeError,()=>new RegExp(/\-/ig,"u"));"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReparse.Boundary.excluded_existing_unicode
#print axioms JsProof.Test262.RegExpReparse.Boundary.excluded_plain
#print axioms JsProof.Test262.RegExpReparse.Boundary.excluded_unsupported
#print axioms JsProof.Test262.RegExpReparse.Boundary.excluded_non_unicode
#print axioms JsProof.Test262.RegExpReparse.Boundary.excluded_hidden
#print axioms JsProof.Test262.RegExpReparse.Boundary.excluded_bad_class

end JsProof.Test262.RegExpReparse.Boundary
