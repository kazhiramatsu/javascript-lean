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

theorem bad_gap : checked r#"var r=/zz/;var data='cat';RegExp.prototype.exec=function(){this.lastIndex=7;return {index:1,length:1};};var pieces=r[Symbol.split](data);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'c');assert.sameValue(pieces[1],'');"# = some false := by kernel_rfl

theorem bad_terminal : checked r#"var r=/zz/;var data='cat';RegExp.prototype.exec=function(){this.lastIndex=7;return {index:1,length:1};};var pieces=r[Symbol.split](data);assert(Array.isArray(pieces));assert.sameValue(pieces.length,1);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'');"# = some false := by kernel_rfl

theorem bad_capture : checked r#"var r=/zz/;var data='cat';RegExp.prototype.exec=function(){this.lastIndex=Infinity;return {length:2,1:'hit'};};var pieces=r[Symbol.split](data);assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],undefined);assert.sameValue(pieces[2],'');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSplitClamp.Controls

#print axioms JsProof.Test262.RegExpSplitClamp.Controls.bad_gap
#print axioms JsProof.Test262.RegExpSplitClamp.Controls.bad_terminal
#print axioms JsProof.Test262.RegExpSplitClamp.Controls.bad_capture
