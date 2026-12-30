import Test262RegExpTestTrailing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTestTrailing.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpTestTrailing.lexAll s | none
  let c ← RegExpTestTrailing.parse ts
  return RegExpTestTrailing.check c

theorem stale : checked r#"function drive(r,flat){r.lastIndex=0;r.test("H2");assert.sameValue(r.lastIndex,flat?0:2);var word="H"+"xy".repeat(11);r.lastIndex=0;r.test(word+"\nend");assert.sameValue(r.lastIndex,flat?0:word.length);}drive(/H.*/g,true);"# = some false := by kernel_rfl
theorem overshoot : checked r#"function drive(r,flat){r.lastIndex=0;r.test("H2");assert.sameValue(r.lastIndex,flat?0:2);var word="H"+"abc".repeat(3);r.lastIndex=0;r.test(word+"\nend");assert.sameValue(r.lastIndex,flat?0:14);}drive(/H.*/y,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpTestTrailing.Wrong.stale
#print axioms JsProof.Test262.RegExpTestTrailing.Wrong.overshoot

end JsProof.Test262.RegExpTestTrailing.Wrong
