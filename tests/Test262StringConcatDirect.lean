import Test262StringConcat
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringConcat.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem direct_identity : checked r#"if('units'.concat()!=='units'){throw new Test262Error('difference'+('units'.concat()));}"# = some true := by kernel_rfl

theorem direct_immediate : checked r#"if(function(){return 'q'}().concat(function(){}(),null)!=='qundefinednull'){throw new Test262Error('difference'+function(){return 'q'}().concat(function(){}(),null));}"# = some true := by kernel_rfl

theorem direct_pair : checked r#"if(new String(9).concat(void 0)!=='9undefined'){throw new Test262Error('difference'+new String(9).concat(void 0));}"# = some true := by kernel_rfl

theorem direct_separate : checked r#"if(String('abc').concat('','d')!=='abcd'){throw new Test262Error('difference'+String('abc').concat('','d'));}
if('x'.concat(true+1)!=='x2'){throw new Test262Error('difference'+'x'.concat(true+1));}"# = some true := by kernel_rfl

theorem direct_utf16 : checked r#"if('\ud83e'.concat('\uddd0')!=='\ud83e\uddd0'){throw new Test262Error('difference'+'\ud83e'.concat('\uddd0'));}"# = some true := by kernel_rfl

theorem direct_hoist : checked r#"var input={toString:function(){return 'x';},valueOf(){return 7;}}
var first='a';
if(first.concat(input,late)!=='axundefined'){throw new Test262Error('difference'+first.concat(input,late));}
var late;"# = some true := by kernel_rfl

end JsProof.Test262.StringConcat.Controls

#print axioms JsProof.Test262.StringConcat.Controls.direct_identity
#print axioms JsProof.Test262.StringConcat.Controls.direct_immediate
#print axioms JsProof.Test262.StringConcat.Controls.direct_pair
#print axioms JsProof.Test262.StringConcat.Controls.direct_separate
#print axioms JsProof.Test262.StringConcat.Controls.direct_utf16
#print axioms JsProof.Test262.StringConcat.Controls.direct_hoist
