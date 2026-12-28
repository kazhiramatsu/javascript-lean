import Test262RegExpReplacementRendering
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpReplacementRendering.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem value_count : checked r#"let calls = 0;
let replaceValue = /m/;
let oldToString = replaceValue.toString.bind(replaceValue);
replaceValue.toString = () => { calls += 1; return oldToString(); };
let newString = 'left'.replace('z', replaceValue);
assert.sameValue(newString,'left');
assert.sameValue(calls,1);
assert.sameValue('abc'.replace('a', /e/), '/e/bc');"# = some true := by kernel_rfl

theorem value_dollar : checked r#"let calls = 0;
let replaceValue = /m/;
let oldToString = replaceValue.toString.bind(replaceValue);
replaceValue.toString = () => { calls += 1; return oldToString(); };
let newString = 'left'.replace('z', replaceValue);
assert.sameValue(newString,'left');
assert.sameValue(calls,1);
assert.sameValue('abc'.replace('a', /$/), '/$/bc');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpReplacementRendering.Controls

#print axioms JsProof.Test262.RegExpReplacementRendering.Controls.value_count
#print axioms JsProof.Test262.RegExpReplacementRendering.Controls.value_dollar
