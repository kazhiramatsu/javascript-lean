import Test262StringBuild
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringBuild.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem times_floor : checked r#"assert.sameValue('Q'.repeat(2.9),'QQ');"# = some true := by kernel_rfl

theorem times_limit : checked r#"var n=2147483647;assert.sameValue(''.repeat(n),'');"# = some true := by kernel_rfl

theorem times_negativezero : checked r#"assert.sameValue('Z'.repeat(-0.9),'');"# = some true := by kernel_rfl

theorem times_big : checked r#"assert.throws(TypeError,function(){'Z'.repeat(4n);});"# = some true := by kernel_rfl

theorem times_infinite : checked r#"assert.throws(RangeError,function(){''.repeat(Infinity);});assert.throws(RangeError,function(){'Z'.repeat(-Infinity);});"# = some true := by kernel_rfl

theorem times_previous : checked r#"var word='x';assert.sameValue(word.repeat(1),word);"# = some true := by kernel_rfl

theorem times_count_first : checked r#"var n=0;var stop={toString:function(){n++;throw new Test262Error();}};var next={toString:function(){n++;return 'V';}};assert.throws(Test262Error,function(){String.prototype.repeat.call(stop,next);});assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem times_ignore : checked r#"var n=0;var stop={toString:function(){n++;throw new Test262Error();}};var next={toString:function(){n++;return 'V';}};assert.sameValue('Q'.repeat(2,stop),'QQ');assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem times_wrongtype : checked r#"assert.throws(TypeError,function(){'Z'.repeat(-1);});"# = some false := by kernel_rfl

theorem times_wrongcount : checked r#"assert.sameValue('Q'.repeat(NaN),'Q');"# = some false := by kernel_rfl

end JsProof.Test262.StringBuild.Controls

#print axioms JsProof.Test262.StringBuild.Controls.times_floor
#print axioms JsProof.Test262.StringBuild.Controls.times_limit
#print axioms JsProof.Test262.StringBuild.Controls.times_negativezero
#print axioms JsProof.Test262.StringBuild.Controls.times_big
#print axioms JsProof.Test262.StringBuild.Controls.times_infinite
#print axioms JsProof.Test262.StringBuild.Controls.times_previous
#print axioms JsProof.Test262.StringBuild.Controls.times_count_first
#print axioms JsProof.Test262.StringBuild.Controls.times_ignore
#print axioms JsProof.Test262.StringBuild.Controls.times_wrongtype
#print axioms JsProof.Test262.StringBuild.Controls.times_wrongcount
