import Test262RegExpParts
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpParts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_receiver : accepted "var pieces=/(p)(q)?/[Symbol.match]('mpnr');assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');assert.sameValue(pieces[2],undefined);assert.sameValue(pieces[3],'nr');" = false := by kernel_rfl

theorem excluded_flags : accepted "var pieces=/(p)(q)?/yy[Symbol.split]('mpnr');assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');assert.sameValue(pieces[2],undefined);assert.sameValue(pieces[3],'nr');" = false := by kernel_rfl

theorem excluded_unknown : accepted "var pieces=/(p)(q)?/[Symbol.split]('mpnr');assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');assert.sameValue(some[2],undefined);assert.sameValue(pieces[3],'nr');" = false := by kernel_rfl

theorem excluded_argument : accepted "var pieces=/(p)(q)?/[Symbol.split](input);assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');assert.sameValue(pieces[2],undefined);assert.sameValue(pieces[3],'nr');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Array=/(p)(q)?/[Symbol.split]('mpnr');assert(Array.isArray(Array));assert.sameValue(Array.length,4);assert.sameValue(Array[0],'m');assert.sameValue(Array[1],'p');assert.sameValue(Array[2],undefined);assert.sameValue(Array[3],'nr');" = false := by kernel_rfl

theorem excluded_override : accepted "RegExp.prototype.exec=0;var pieces=/(p)(q)?/[Symbol.split]('mpnr');assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');assert.sameValue(pieces[2],undefined);assert.sameValue(pieces[3],'nr');" = false := by kernel_rfl

theorem excluded_extra : accepted "var pieces=/(p)(q)?/[Symbol.split]('mpnr');assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');assert.sameValue(pieces[2],undefined);assert.sameValue(pieces[3],'nr');pieces.pop();" = false := by kernel_rfl

theorem excluded_third : accepted "var pieces=/(p)(q)?/[Symbol.split]('mpnr',3,4);assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');assert.sameValue(pieces[2],undefined);assert.sameValue(pieces[3],'nr');" = false := by kernel_rfl

theorem excluded_new : accepted "var pieces=new /(p)(q)?/[Symbol.split]('mpnr');assert(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');assert.sameValue(pieces[2],undefined);assert.sameValue(pieces[3],'nr');" = false := by kernel_rfl

theorem excluded_alert : accepted "var pieces=/(p)(q)?/[Symbol.split]('mpnr');oops(Array.isArray(pieces));assert.sameValue(pieces.length,4);assert.sameValue(pieces[0],'m');assert.sameValue(pieces[1],'p');assert.sameValue(pieces[2],undefined);assert.sameValue(pieces[3],'nr');" = false := by kernel_rfl

end JsProof.Test262.RegExpParts.Boundary

#print axioms JsProof.Test262.RegExpParts.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpParts.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpParts.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpParts.Boundary.excluded_argument
#print axioms JsProof.Test262.RegExpParts.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpParts.Boundary.excluded_override
#print axioms JsProof.Test262.RegExpParts.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpParts.Boundary.excluded_third
#print axioms JsProof.Test262.RegExpParts.Boundary.excluded_new
#print axioms JsProof.Test262.RegExpParts.Boundary.excluded_alert
