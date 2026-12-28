import Test262RegExpModifierParts
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpModifierParts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem scan_multibyte : checked r#"var a=/(?s:.)/;
assert(a.test('λ'));
assert(!a.dotAll);"# = some true := by kernel_rfl

theorem scan_constructor : checked r#"var a=new RegExp('(?s-:^.$)');
assert(a.test('\r'));
assert(!a.test('ab'));"# = some true := by kernel_rfl

theorem scan_cursor : checked r#"var a=/(?s:.)/g;
assert(a.test('\n'));
assert(!a.test('\n'));
assert(a.test('\n'));"# = some true := by kernel_rfl

theorem scan_two : checked r#"var a=/(?s:.)/;
assert(a.test('π'));
var b=/x/;
assert(!b.test('π'));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpModifierParts.Controls

#print axioms JsProof.Test262.RegExpModifierParts.Controls.scan_multibyte
#print axioms JsProof.Test262.RegExpModifierParts.Controls.scan_constructor
#print axioms JsProof.Test262.RegExpModifierParts.Controls.scan_cursor
#print axioms JsProof.Test262.RegExpModifierParts.Controls.scan_two
