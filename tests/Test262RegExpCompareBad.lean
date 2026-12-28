import Test262RegExpCompare
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCompare.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_stale : checked r#"var e=/u/g;assert.sameValue(e.test('u'),e.exec('u')!==null);"# = some false := by kernel_rfl

theorem bad_first : checked r#"var e=/ab/;assert.sameValue(e.test('no'),e.exec('ab')!==null);"# = some false := by kernel_rfl

theorem bad_second : checked r#"var data=new Number(1.25);var e=/25|52/;assert.sameValue(e.test(data),e.exec('other')!==null,'read twice');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCompare.Controls

#print axioms JsProof.Test262.RegExpCompare.Controls.bad_stale
#print axioms JsProof.Test262.RegExpCompare.Controls.bad_first
#print axioms JsProof.Test262.RegExpCompare.Controls.bad_second
