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

theorem inputs_empty : checked r#"var original=new RegExp();var x=new RegExp(original,"y");assert(x.sticky);"# = some true := by kernel_rfl

theorem inputs_nested : checked r#"var x=new RegExp(new RegExp("z","i"),"");assert(!x.test("Z"));"# = some true := by kernel_rfl

theorem inputs_call : checked r#"var x=new RegExp(RegExp("a","i"));assert(x.test("A"));"# = some true := by kernel_rfl

theorem inputs_named : checked r#"var initial=/abc/i; var x=new RegExp(initial,undefined);assert(x.ignoreCase);"# = some true := by kernel_rfl

theorem inputs_sequence : checked r#"var x=new RegExp(/q/i,"");assert(!x.test("Q"));var y=new RegExp(/q/,"i");assert(y.test("Q"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCopy.Controls

#print axioms JsProof.Test262.RegExpCopy.Controls.inputs_empty
#print axioms JsProof.Test262.RegExpCopy.Controls.inputs_nested
#print axioms JsProof.Test262.RegExpCopy.Controls.inputs_call
#print axioms JsProof.Test262.RegExpCopy.Controls.inputs_named
#print axioms JsProof.Test262.RegExpCopy.Controls.inputs_sequence
