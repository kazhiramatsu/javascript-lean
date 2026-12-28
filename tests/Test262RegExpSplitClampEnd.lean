import Test262RegExpSplitClamp
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSplitClamp.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem end_high : checked r#"var r=/zz/;var data='cat';RegExp.prototype.exec=function(){this.lastIndex=7;return {index:1,length:1};};var pieces=r[Symbol.split](data);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'');"# = some true := by kernel_rfl

theorem end_infinite : checked r#"var r=/zz/;var data='cat';RegExp.prototype.exec=function(){this.lastIndex=Infinity;return {length:2,1:'hit'};};var pieces=r[Symbol.split](data);assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'hit');assert.sameValue(pieces[2],'');"# = some true := by kernel_rfl

theorem end_stationary : checked r#"var r=/zz/;var data='cat';RegExp.prototype.exec=function(){this.lastIndex=1.3;return {length:0};};var pieces=r[Symbol.split](data);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'at');"# = some true := by kernel_rfl

theorem end_start : checked r#"var r=/zz/;var data='cat';RegExp.prototype.exec=function(){this.lastIndex=0;return [];};var pieces=r[Symbol.split](data);assert(Array.isArray(pieces));assert.sameValue(pieces.length,1);assert.sameValue(pieces[0],'cat');"# = some true := by kernel_rfl

theorem end_absent : checked r#"var r=/zz/;var data='cat';RegExp.prototype.exec=function(){this.lastIndex=8;return null;};var pieces=r[Symbol.split](data);assert(Array.isArray(pieces));assert.sameValue(pieces.length,1);assert.sameValue(pieces[0],'cat');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSplitClamp.Controls

#print axioms JsProof.Test262.RegExpSplitClamp.Controls.end_high
#print axioms JsProof.Test262.RegExpSplitClamp.Controls.end_infinite
#print axioms JsProof.Test262.RegExpSplitClamp.Controls.end_stationary
#print axioms JsProof.Test262.RegExpSplitClamp.Controls.end_start
#print axioms JsProof.Test262.RegExpSplitClamp.Controls.end_absent
