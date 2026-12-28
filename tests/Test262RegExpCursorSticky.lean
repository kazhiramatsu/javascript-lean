import Test262RegExpCursor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCursor.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem sticky_reset : checked r#"var rx=/b/y;rx.lastIndex=1;rx.exec('aac');assert.sameValue(rx.lastIndex,0);"# = some true := by kernel_rfl

theorem sticky_throw : checked r#"var rx=/b/y;Object.defineProperty(rx,'lastIndex',{writable:false});assert.throws(TypeError,function(){rx.test('za');});"# = some true := by kernel_rfl

theorem sticky_readonly : checked r#"var rx=/b/y;Object.defineProperty(rx,'lastIndex',{writable:false});assert.throws(TypeError,function(){rx.exec('ba');});"# = some true := by kernel_rfl

theorem sticky_miss : checked r#"assert.sameValue(/z/y.exec('yz'),null);"# = some true := by kernel_rfl

theorem sticky_match : checked r#"var rx=/a./y;rx.lastIndex=1;assert.sameValue(rx.test('za!'),true);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCursor.Controls

#print axioms JsProof.Test262.RegExpCursor.Controls.sticky_reset
#print axioms JsProof.Test262.RegExpCursor.Controls.sticky_throw
#print axioms JsProof.Test262.RegExpCursor.Controls.sticky_readonly
#print axioms JsProof.Test262.RegExpCursor.Controls.sticky_miss
#print axioms JsProof.Test262.RegExpCursor.Controls.sticky_match
