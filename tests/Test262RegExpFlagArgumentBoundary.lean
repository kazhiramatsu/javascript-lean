import Test262RegExpFlagArgument
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagArgument.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpFlagArgument.lexAll s | return false
  return (RegExpFlagArgument.parse ts).isSome

theorem excluded_proto : admitted r#"assert.sameValue(RegExp.prototype.flags,"");"# = false := by kernel_rfl
theorem excluded_dupe : admitted r#"assert.sameValue(RegExp(/x/ii).flags,"i");"# = false := by kernel_rfl
theorem excluded_escape : admitted r#"assert.sameValue(RegExp(/\q/u).flags,"u");"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(RegExp(/v/,"s","i").flags,"s");"# = false := by kernel_rfl
theorem excluded_call : admitted r#"assert.sameValue(/a/.compile.call(/z/,"a").flags,"");"# = false := by kernel_rfl
theorem excluded_error : admitted r#"assert.throws(URIError,()=>RegExp(/p/,null));"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagArgument.Boundary.excluded_proto
#print axioms JsProof.Test262.RegExpFlagArgument.Boundary.excluded_dupe
#print axioms JsProof.Test262.RegExpFlagArgument.Boundary.excluded_escape
#print axioms JsProof.Test262.RegExpFlagArgument.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpFlagArgument.Boundary.excluded_call
#print axioms JsProof.Test262.RegExpFlagArgument.Boundary.excluded_error

end JsProof.Test262.RegExpFlagArgument.Boundary
