import Test262RegExpOutput
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpOutput.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem omit_after : checked r#"(/cab/).test("scab");var hit=new RegExp("(.|\n|\r)*","").exec()[0];assert.notSameValue(hit,"scab");assert.sameValue(hit,"undefined","argument");"# = some true := by kernel_rfl

theorem omit_miss : checked r#"(/bad/g).test("okay"); var x=new RegExp("def").exec()[0]; assert.sameValue(x,"def");"# = some true := by kernel_rfl

theorem omit_group : checked r#"var got=new RegExp("(d)(e)").exec()[0];assert.sameValue(got,"de");"# = some true := by kernel_rfl

theorem omit_explicit : checked r#"var got=new RegExp("(.|\r|\n)*").exec("x\ny")[0];assert.sameValue(got,"x\ny");"# = some true := by kernel_rfl

theorem omit_zero : checked r#"var got=new RegExp("a*").exec()[0];assert.sameValue(got,"");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpOutput.Controls

#print axioms JsProof.Test262.RegExpOutput.Controls.omit_after
#print axioms JsProof.Test262.RegExpOutput.Controls.omit_miss
#print axioms JsProof.Test262.RegExpOutput.Controls.omit_group
#print axioms JsProof.Test262.RegExpOutput.Controls.omit_explicit
#print axioms JsProof.Test262.RegExpOutput.Controls.omit_zero
