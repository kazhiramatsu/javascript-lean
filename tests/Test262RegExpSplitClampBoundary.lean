import Test262RegExpSplitClamp
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitClamp.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_owner : accepted "var r=/zz/;var data='cat';RegExp.prototype.exec=function(){r.lastIndex=7;return {index:1,length:1};};var pieces=r[Symbol.split](data);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'');" = false := by kernel_rfl

theorem excluded_override : accepted "var r=/zz/;var data='cat';RegExp.prototype.test=function(){this.lastIndex=7;return {index:1,length:1};};var pieces=r[Symbol.split](data);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'');" = false := by kernel_rfl

theorem excluded_subject : accepted "var r=/zz/;var data='cat';RegExp.prototype.exec=function(){this.lastIndex=7;return {index:1,length:1};};var pieces=r[Symbol.split](x);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var r=/zz/;var RegExp='cat';RegExp.prototype.exec=function(){this.lastIndex=7;return {index:1,length:1};};var pieces=r[Symbol.split](RegExp);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'');" = false := by kernel_rfl

theorem excluded_tail : accepted "var r=/zz/;var data='cat';RegExp.prototype.exec=function(){this.lastIndex=7;return {index:1,length:1};};var pieces=r[Symbol.split](data);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'');r.exec('ok');" = false := by kernel_rfl

end JsProof.Test262.RegExpSplitClamp.Boundary

#print axioms JsProof.Test262.RegExpSplitClamp.Boundary.excluded_owner
#print axioms JsProof.Test262.RegExpSplitClamp.Boundary.excluded_override
#print axioms JsProof.Test262.RegExpSplitClamp.Boundary.excluded_subject
#print axioms JsProof.Test262.RegExpSplitClamp.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSplitClamp.Boundary.excluded_tail
