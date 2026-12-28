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

theorem fresh_many : checked r#"function factory(){ return /x/; }
assert.notSameValue(factory(),factory());
var out=[];
for(var k=0;k<3;++k){out[k]=/a/g;}
assert.notSameValue(out[1],out[2]);"# = some true := by kernel_rfl

theorem fresh_equal : checked r#"function factory(){ return /x/; }
assert.notSameValue(factory(),factory());
var out=[];
for(var k=0;k<3;++k){out[k]=/a/g;}
assert.sameValue(out[2],out[2]);"# = some true := by kernel_rfl

theorem fresh_empty_group : checked r#"function factory(){ return /(?:)/im; }
assert.notSameValue(factory(),factory());
var out=[];
for(var k=0;k<3;++k){out[k]=/(?:)/y;}
assert.notSameValue(out[0],out[2]);"# = some true := by kernel_rfl

theorem fresh_one : checked r#"function factory(){ return /x/; }
assert.notSameValue(factory(),factory());
var out=[];
for(var k=0;k<1;++k){out[k]=/a/g;}
assert.sameValue(out[0],out[0]);"# = some true := by kernel_rfl

theorem fresh_message : checked r#"function factory(){ return /x/; }
assert.notSameValue(factory(),factory(),"new");
var out=[];
for(var k=0;k<3;++k){out[k]=/a/g;}
assert.notSameValue(out[0],out[2]);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpFactory.Controls

#print axioms JsProof.Test262.RegExpFactory.Controls.fresh_many
#print axioms JsProof.Test262.RegExpFactory.Controls.fresh_equal
#print axioms JsProof.Test262.RegExpFactory.Controls.fresh_empty_group
#print axioms JsProof.Test262.RegExpFactory.Controls.fresh_one
#print axioms JsProof.Test262.RegExpFactory.Controls.fresh_message
