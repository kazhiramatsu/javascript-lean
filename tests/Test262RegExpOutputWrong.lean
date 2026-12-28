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

theorem wrong_seed : checked r#"var s="xa";var r=new RegExp("a");var ok=true;ok=r.exec(s).toString() === "x";assert(ok);"# = some false := by kernel_rfl

theorem wrong_previous : checked r#"(/a/).test("ba"); var x=new RegExp(".+").exec()[0];assert.sameValue(x,"ba");"# = some false := by kernel_rfl

theorem wrong_ignored : checked r#"var word="xy";var exp=new RegExp("(x)y");var out=false;out=exp.exec(word).toString() === "xy";assert(out);"# = some false := by kernel_rfl

theorem wrong_capture : checked r#"var got=new RegExp("(d)e").exec()[0];assert.sameValue(got,"d");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpOutput.Controls

#print axioms JsProof.Test262.RegExpOutput.Controls.wrong_seed
#print axioms JsProof.Test262.RegExpOutput.Controls.wrong_previous
#print axioms JsProof.Test262.RegExpOutput.Controls.wrong_ignored
#print axioms JsProof.Test262.RegExpOutput.Controls.wrong_capture
