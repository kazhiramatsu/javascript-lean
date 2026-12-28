import Test262RegExpTrack
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpTrack.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem repeat_switch : checked r#"let outcome = /(?:(?:(?<n>r)|(?<n>s))\k<n>){2}/.test("ssrr"); assert(outcome);"# = some true := by kernel_rfl

theorem repeat_clear : checked r#"let result = /(?:(?:(?<n>r)|(?<n>s)|t)\k<n>){2}/.test("rrt"); assert.sameValue(result, true);"# = some true := by kernel_rfl

theorem repeat_empty : checked r#"assert(/(?:(?<z>)|(?<z>x))\k<z>y/.test("y"));"# = some true := by kernel_rfl

theorem repeat_zero : checked r#"assert(/(?:(?<q>a)|(?<q>b)){0}\k<q>c/.test("c"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpTrack.Controls

#print axioms JsProof.Test262.RegExpTrack.Controls.repeat_switch
#print axioms JsProof.Test262.RegExpTrack.Controls.repeat_clear
#print axioms JsProof.Test262.RegExpTrack.Controls.repeat_empty
#print axioms JsProof.Test262.RegExpTrack.Controls.repeat_zero
