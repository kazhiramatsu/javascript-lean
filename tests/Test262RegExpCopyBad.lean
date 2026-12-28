import Test262RegExpCopy
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCopy.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_reset : checked r#"var r=new RegExp(/x/g,"");assert(r.global);"# = some false := by kernel_rfl

theorem bad_local : checked r#"var r=new RegExp(/(?m:^x)/m,"");assert(!r.test("\nx"));"# = some false := by kernel_rfl

theorem bad_flags : checked r#"var r=new RegExp(/x/g);assert(!r.global);"# = some false := by kernel_rfl

theorem bad_case : checked r#"var r=new RegExp(/x/,"i");assert(!r.test("X"));"# = some false := by kernel_rfl

theorem bad_alias : checked r#"var arg=/x/; var r=new RegExp(arg,"g");assert(!r.global);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCopy.Controls

#print axioms JsProof.Test262.RegExpCopy.Controls.bad_reset
#print axioms JsProof.Test262.RegExpCopy.Controls.bad_local
#print axioms JsProof.Test262.RegExpCopy.Controls.bad_flags
#print axioms JsProof.Test262.RegExpCopy.Controls.bad_case
#print axioms JsProof.Test262.RegExpCopy.Controls.bad_alias
