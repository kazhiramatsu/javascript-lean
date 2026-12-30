import Test262RegExpTestTrailing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTestTrailing.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpTestTrailing.lexAll s | return false
  return (RegExpTestTrailing.parse ts).isSome

theorem excluded_method : admitted r#"function drive(r,flat){r.lastIndex=0;r.test("H2");assert.sameValue(r.lastIndex,flat?0:2);var word="H"+"xy".trim(11);r.lastIndex=0;r.test(word+"\nend");assert.sameValue(r.lastIndex,flat?0:word.length);}drive(/H.*/y,false);"# = false := by kernel_rfl
theorem excluded_wrong : admitted r#"function drive(r,flat){r.lastIndex=0;r.test("H2");assert.sameValue(r.lastIndex,flat?0:2);var word="H"+"xy".repeat(11);r.lastIndex=0;r.test(word+"\nend");assert.sameValue(r.lastIndex,flat?0:wrong.length);}drive(/H.*/y,false);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function drive(r,flat){r.lastIndex=0;r.test("H2");assert.sameValue(r.lastIndex,flat?0:2);var r="H"+"xy".repeat(11);r.lastIndex=0;r.test(word+"\nend");assert.sameValue(r.lastIndex,flat?0:word.length);}drive(/H.*/y,false);"# = false := by kernel_rfl
theorem excluded_escape : admitted r#"function drive(r,flat){r.lastIndex=0;r.test("H2");assert.sameValue(r.lastIndex,flat?0:2);var word="H"+"xy".repeat(11);r.lastIndex=0;r.test(word+"\nend");assert.sameValue(r.lastIndex,flat?0:word.length);}drive(/\w.*/y,false);"# = false := by kernel_rfl
theorem excluded_count : admitted r#"function drive(r,flat){r.lastIndex=0;r.test("H2");assert.sameValue(r.lastIndex,flat?0:2);var word="H"+"xy".repeat(-1);r.lastIndex=0;r.test(word+"\nend");assert.sameValue(r.lastIndex,flat?0:word.length);}drive(/H.*/y,false);"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"function drive(r,flat){r.lastIndex=0;k.test("H2");assert.sameValue(r.lastIndex,flat?0:2);var word="H"+"xy".repeat(11);r.lastIndex=0;r.test(word+"\nend");assert.sameValue(r.lastIndex,flat?0:word.length);}drive(/H.*/y,false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpTestTrailing.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpTestTrailing.Boundary.excluded_wrong
#print axioms JsProof.Test262.RegExpTestTrailing.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpTestTrailing.Boundary.excluded_escape
#print axioms JsProof.Test262.RegExpTestTrailing.Boundary.excluded_count
#print axioms JsProof.Test262.RegExpTestTrailing.Boundary.excluded_receiver

end JsProof.Test262.RegExpTestTrailing.Boundary
