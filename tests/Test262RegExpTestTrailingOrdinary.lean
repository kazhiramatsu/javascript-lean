import Test262RegExpTestTrailing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTestTrailing.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpTestTrailing.lexAll s | none
  let c ← RegExpTestTrailing.parse ts
  return RegExpTestTrailing.check c

theorem long_tail : checked r#"function drive(r,flat){r.lastIndex=0;r.test("H2");assert.sameValue(r.lastIndex,flat?0:2);r.lastIndex=0;r.test("H9\rxyz");assert.sameValue(r.lastIndex,flat?0:2);var word="H"+"xy".repeat(30200);r.lastIndex=0;r.test(word);assert.sameValue(r.lastIndex,flat?0:word.length);r.lastIndex=0;r.test(word+"\nend");assert.sameValue(r.lastIndex,flat?0:word.length);}drive(/H.*/g,false);drive(/H.*/,true);drive(/H.*/y,false);drive(/H.*/gy,false);"# = some true := by kernel_rfl
theorem plain : checked r#"function drive(r,flat){r.lastIndex=0;r.test("H2");assert.sameValue(r.lastIndex,flat?0:2);var word="H"+"xy".repeat(11);r.lastIndex=0;r.test(word+"\nend");assert.sameValue(r.lastIndex,flat?0:word.length);}drive(/H.*/,true);"# = some true := by kernel_rfl
theorem pair : checked r#"function drive(r,flat){r.lastIndex=0;r.test("H2");assert.sameValue(r.lastIndex,flat?0:2);var word="H"+"\ud83d\ude03".repeat(4);r.lastIndex=0;r.test(word+"\u2029abc");assert.sameValue(r.lastIndex,flat?0:9);}drive(/H.*/yg,false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpTestTrailing.Ordinary.long_tail
#print axioms JsProof.Test262.RegExpTestTrailing.Ordinary.plain
#print axioms JsProof.Test262.RegExpTestTrailing.Ordinary.pair

end JsProof.Test262.RegExpTestTrailing.Ordinary
