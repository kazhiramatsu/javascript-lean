import Test262RegExpItems
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpItems.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_getter : accepted "var hits=/(z)/g[Symbol.match]('zxz');assert.sameValue(hits.unknown,undefined);" = false := by kernel_rfl

theorem excluded_wrong_name : accepted "var hits=/(z)/g[Symbol.match]('zxz');assert.sameValue(other.length,2);" = false := by kernel_rfl

theorem excluded_array : accepted "var Array=/(z)/g[Symbol.match]('zxz');assert(Array.isArray(Array));" = false := by kernel_rfl

theorem excluded_extra : accepted "var hits=/(z)/g[Symbol.match]('zxz');assert(Array.isArray(hits));assert(!Object.prototype.hasOwnProperty.call(hits,'input'),'own input');assert.sameValue(hits.input,undefined);assert.sameValue(hits.length,2);assert.sameValue(hits[1],'z');false;" = false := by kernel_rfl

theorem excluded_missing : accepted "var hits=/(z)/g[Symbol.match]('zxz');" = false := by kernel_rfl

theorem excluded_receiver : accepted "var rx=/./y;var hits;rx.lastIndex='2.6';hits=other[Symbol.match]('xyz');assert(Array.isArray(hits));assert(!Object.prototype.hasOwnProperty.call(hits,'input'),'own input');assert.sameValue(hits.input,undefined);assert.sameValue(hits.length,2);assert.sameValue(hits[1],'z');" = false := by kernel_rfl

theorem excluded_numeric : accepted "var hits=/(z)/g[Symbol.match]('zxz');assert.sameValue(hits[4294967295],undefined);" = false := by kernel_rfl

theorem excluded_inverted : accepted "var hits=/(z)/g[Symbol.match]('zxz');assert(Object.prototype.hasOwnProperty.call(hits,'index'));" = false := by kernel_rfl

theorem excluded_unguarded : accepted "var hits=/(m)(n)?/u[Symbol.match]('pm');assert(Array.isArray(hits));assert(!Object.prototype.hasOwnProperty.call(hits,'input'),'own input');assert.sameValue(hits.input,undefined);assert.sameValue(hits.length,2);assert.sameValue(hits[1],'z');" = false := by kernel_rfl

end JsProof.Test262.RegExpItems.Boundary

#print axioms JsProof.Test262.RegExpItems.Boundary.excluded_getter
#print axioms JsProof.Test262.RegExpItems.Boundary.excluded_wrong_name
#print axioms JsProof.Test262.RegExpItems.Boundary.excluded_array
#print axioms JsProof.Test262.RegExpItems.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpItems.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpItems.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpItems.Boundary.excluded_numeric
#print axioms JsProof.Test262.RegExpItems.Boundary.excluded_inverted
#print axioms JsProof.Test262.RegExpItems.Boundary.excluded_unguarded
