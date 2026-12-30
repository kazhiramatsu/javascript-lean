import Test262StringIteratorForeign
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIteratorForeign.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringIteratorForeign.lexAll s | none
  let c ← StringIteratorForeign.parse ts
  return StringIteratorForeign.check c

theorem later : checked r#"function localProbe(){var a="h"[Symbol.iterator](); assert.throws(TypeError,()=>a.next.call(Object.getPrototypeOf(a)));} localProbe(); function crossProbe(){var b="z"[Symbol.iterator](); assert.deepEqual(b.next.call($262.createRealm().global.eval('"x"[Symbol.iterator]()')),{value:"x",done:false})} crossProbe();"# = some true := by kernel_rfl
theorem pair : checked r#"function localProbe(){var a="\u{1f609}"[Symbol.iterator](); assert.throws(TypeError,()=>a.next.call(Object.getPrototypeOf(a)), 'bad receiver');} localProbe(); function crossProbe(){var b="z"[Symbol.iterator](); assert.deepEqual(b.next.call($262.createRealm().global.eval('"x"[Symbol.iterator]()')),{value:"x",done:false});} crossProbe();"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringIteratorForeign.Ordinary.later
#print axioms JsProof.Test262.StringIteratorForeign.Ordinary.pair

end JsProof.Test262.StringIteratorForeign.Ordinary
