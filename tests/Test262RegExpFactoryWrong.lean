import Test262RegExpFactory
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpFactory.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_call : checked r#"function factory(){ return /x/; }
assert.sameValue(factory(),factory());
var out=[];
for(var k=0;k<3;++k){out[k]=/a/g;}
assert.notSameValue(out[1],out[2]);"# = some false := by kernel_rfl

theorem wrong_slots : checked r#"function factory(){ return /x/; }
assert.notSameValue(factory(),factory());
var out=[];
for(var k=0;k<3;++k){out[k]=/a/g;}
assert.sameValue(out[1],out[2]);"# = some false := by kernel_rfl

theorem wrong_same : checked r#"function factory(){ return /x/; }
assert.notSameValue(factory(),factory());
var out=[];
for(var k=0;k<3;++k){out[k]=/a/g;}
assert.notSameValue(out[1],out[1]);"# = some false := by kernel_rfl

theorem wrong_far : checked r#"function factory(){ return /x/; }
assert.notSameValue(factory(),factory());
var out=[];
for(var k=0;k<5;++k){out[k]=/a/g;}
assert.sameValue(out[0],out[4]);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpFactory.Controls

#print axioms JsProof.Test262.RegExpFactory.Controls.wrong_call
#print axioms JsProof.Test262.RegExpFactory.Controls.wrong_slots
#print axioms JsProof.Test262.RegExpFactory.Controls.wrong_same
#print axioms JsProof.Test262.RegExpFactory.Controls.wrong_far
