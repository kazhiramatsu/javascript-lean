import Test262RegExpWide
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpWide.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem span_concat : checked r#"var x=new RegExp("s{"+"2"+",5}"); assert(x.test("1sss"));"# = some true := by kernel_rfl

theorem span_lazy : checked r#"var r=new RegExp("H{1,3}?"); assert(r.test("aH"));"# = some true := by kernel_rfl

theorem span_empty : checked r#"var r=new RegExp("z{0}","u"); assert(r.test(""));"# = some true := by kernel_rfl

theorem span_two : checked r#"var r=new RegExp("Z{2}"); assert(!r.test("zZ")); var t=new RegExp("Z{1}"); assert(t.test("zZ"));"# = some true := by kernel_rfl

theorem span_supplement : checked r#"var r=new RegExp("a{2}","u"); assert(!r.test("\u{1F643}a"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpWide.Controls

#print axioms JsProof.Test262.RegExpWide.Controls.span_concat
#print axioms JsProof.Test262.RegExpWide.Controls.span_lazy
#print axioms JsProof.Test262.RegExpWide.Controls.span_empty
#print axioms JsProof.Test262.RegExpWide.Controls.span_two
#print axioms JsProof.Test262.RegExpWide.Controls.span_supplement
