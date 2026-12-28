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

theorem array_join : checked r#"var hay="!abcd"; var needle=new RegExp("(a)(b)"); var yes=false; yes=needle.exec(hay).toString() === "ab,a,b"; assert(yes);"# = some true := by kernel_rfl

theorem array_hole : checked r#"var sub="ab"; var rx=new RegExp("(x)?a(b)"); var ok=false; ok=rx.exec(sub).toString() === "ab,,b"; assert(ok,"missing");"# = some true := by kernel_rfl

theorem array_alt : checked r#"var s="y"; var exp=new RegExp("(x)|(y)"); var ok=true; ok=exp.exec(s).toString() === "y,,y"; assert(ok);"# = some true := by kernel_rfl

theorem array_flag : checked r#"var s="a43"; var rx=new RegExp("43","g"); var ok=false; ok=rx.exec(s).toString() !== "a43"; assert(ok);"# = some true := by kernel_rfl

theorem array_zero : checked r#"var s="q"; var rx=new RegExp(""); var ok=false; ok=rx.exec(s).toString() === ""; assert(ok);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpOutput.Controls

#print axioms JsProof.Test262.RegExpOutput.Controls.array_join
#print axioms JsProof.Test262.RegExpOutput.Controls.array_hole
#print axioms JsProof.Test262.RegExpOutput.Controls.array_alt
#print axioms JsProof.Test262.RegExpOutput.Controls.array_flag
#print axioms JsProof.Test262.RegExpOutput.Controls.array_zero
