import Test262RegExpModifier
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpModifier.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem modes_newline : checked r#"var rx=/(?s-:.x)/;assert(rx.test("\nx"));assert(!rx.dotAll);"# = some true := by kernel_rfl

theorem modes_nested : checked r#"var rx=/(?i:a(?-i:b))c/;assert(rx.test("Abc"));assert(!rx.test("ABc"));assert(!rx.test("AbC"));"# = some true := by kernel_rfl

theorem modes_remove : checked r#"var rx=/(?m-i:^a$)/i;assert(rx.ignoreCase);assert(!rx.multiline);assert(rx.test("\na\n"));"# = some true := by kernel_rfl

theorem modes_backref : checked r#"var rx=/(q)(?i:\1)/;assert(rx.test("qQ"));assert(!rx.test("Qq"));"# = some true := by kernel_rfl

theorem modes_choices : checked r#"var r=/(?s:q.)|x./;assert(!r.test("x\n"));assert(r.test("q\n"));"# = some true := by kernel_rfl

theorem modes_negated : checked r#"var r=/(?i:[^a-b])/;assert(!r.test("B"));assert(r.test("C"));"# = some true := by kernel_rfl

theorem modes_units : checked r#"var q=/(?s:^.$)/;assert(q.test("λ"));assert(q.test("\uDFFF"));assert(!q.test("\u{1F442}"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpModifier.Controls

#print axioms JsProof.Test262.RegExpModifier.Controls.modes_newline
#print axioms JsProof.Test262.RegExpModifier.Controls.modes_nested
#print axioms JsProof.Test262.RegExpModifier.Controls.modes_remove
#print axioms JsProof.Test262.RegExpModifier.Controls.modes_backref
#print axioms JsProof.Test262.RegExpModifier.Controls.modes_choices
#print axioms JsProof.Test262.RegExpModifier.Controls.modes_negated
#print axioms JsProof.Test262.RegExpModifier.Controls.modes_units
