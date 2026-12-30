import Test262StringIteratorForeign
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIteratorForeign.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringIteratorForeign.lexAll s | return false
  return (StringIteratorForeign.parse ts).isSome

theorem excluded_payload : admitted r#"function localProbe(){var a="h"[Symbol.iterator](); assert.throws(TypeError,()=>a.next.call(Object.getPrototypeOf(a)));} localProbe(); function crossProbe(){var b="z"[Symbol.iterator](); assert.deepEqual(b.next.call($262.createRealm().global.eval('"y"[Symbol.iterator]()')),{value:"x",done:false})} crossProbe();"# = false := by kernel_rfl
theorem excluded_additional : admitted r#"function localProbe(){var a="h"[Symbol.iterator](); assert.throws(TypeError,()=>a.next.call(Object.getPrototypeOf(a)));} localProbe(); function crossProbe(){var b="z"[Symbol.iterator](); assert.deepEqual(b.next.call($262.createRealm().global.eval('"x"[Symbol.iterator]();1')),{value:"x",done:false})} crossProbe();"# = false := by kernel_rfl
theorem excluded_home : admitted r#"function localProbe(){var a="h"[Symbol.iterator](); assert.throws(TypeError,()=>a.next.call(Object.getPrototypeOf(a)));} localProbe(); function crossProbe(){var b="z"[Symbol.iterator](); assert.deepEqual(b.next.call(eval('"x"[Symbol.iterator]()')),{value:"x",done:false})} crossProbe();"# = false := by kernel_rfl
theorem excluded_prototype : admitted r#"function localProbe(){var a="h"[Symbol.iterator](); assert.throws(TypeError,()=>a.next.call(a));} localProbe(); function crossProbe(){var b="z"[Symbol.iterator](); assert.deepEqual(b.next.call($262.createRealm().global.eval('"x"[Symbol.iterator]()')),{value:"x",done:false})} crossProbe();"# = false := by kernel_rfl
theorem excluded_substitution : admitted r#"function localProbe(){var a="h"[Symbol.iterator](); assert.throws(TypeError,()=>a.next.call(Object.getPrototypeOf(a)));} localProbe(); function crossProbe(){var b="z"[Symbol.iterator](); assert.deepEqual(a.next.call($262.createRealm().global.eval('"x"[Symbol.iterator]()')),{value:"x",done:false})} crossProbe();"# = false := by kernel_rfl
theorem excluded_uncalled : admitted r#"function localProbe(){var a="h"[Symbol.iterator](); assert.throws(TypeError,()=>a.next.call(Object.getPrototypeOf(a)));}  function crossProbe(){var b="z"[Symbol.iterator](); assert.deepEqual(b.next.call($262.createRealm().global.eval('"x"[Symbol.iterator]()')),{value:"x",done:false})} crossProbe();"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function localProbe(){var a="h"[Symbol.iterator](); assert.throws(TypeError,()=>a.next.call(Object.getPrototypeOf(a)));} localProbe(); function String(){var b="z"[Symbol.iterator](); assert.deepEqual(b.next.call($262.createRealm().global.eval('"x"[Symbol.iterator]()')),{value:"x",done:false})} String();"# = false := by kernel_rfl
theorem excluded_double : admitted r#"function localProbe(){var a="h"[Symbol.iterator](); assert.throws(TypeError,()=>a.next.call(Object.getPrototypeOf(a)));} localProbe(); function crossProbe(){var b="z"[Symbol.iterator](); assert.deepEqual(b.next.call($262.createRealm().global.eval('"x"[Symbol.iterator]()')),{value:"x",done:false})} crossProbe();crossProbe();"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringIteratorForeign.Boundary.excluded_payload
#print axioms JsProof.Test262.StringIteratorForeign.Boundary.excluded_additional
#print axioms JsProof.Test262.StringIteratorForeign.Boundary.excluded_home
#print axioms JsProof.Test262.StringIteratorForeign.Boundary.excluded_prototype
#print axioms JsProof.Test262.StringIteratorForeign.Boundary.excluded_substitution
#print axioms JsProof.Test262.StringIteratorForeign.Boundary.excluded_uncalled
#print axioms JsProof.Test262.StringIteratorForeign.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringIteratorForeign.Boundary.excluded_double

end JsProof.Test262.StringIteratorForeign.Boundary
