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

theorem flags_subject : checked r#"var x=new RegExp(/(?i:q)z/i,"");assert(!x.ignoreCase);assert(x.test("Qz"));assert(!x.test("QZ"));"# = some true := by kernel_rfl

theorem flags_off : checked r#"var x=new RegExp(/(?-i:q)z/,"i");assert(x.ignoreCase);assert(x.test("qZ"));assert(!x.test("Qz"));"# = some true := by kernel_rfl

theorem flags_multiline : checked r#"var r=new RegExp(/(?m:^q$)/m,"");assert(r.test("\nq\n"));assert(!r.multiline);"# = some true := by kernel_rfl

theorem flags_dot : checked r#"var r=new RegExp(/(?-s:^.$)/,"s");assert(!r.test("\n"));assert(r.dotAll);"# = some true := by kernel_rfl

theorem flags_omit : checked r#"var x=new RegExp(/x/g);assert(x.global);assert(x.test("x"));assert(!x.test("x"));"# = some true := by kernel_rfl

theorem flags_void : checked r#"var x=new RegExp(/x/g,void 0);assert(x.global);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCopy.Controls

#print axioms JsProof.Test262.RegExpCopy.Controls.flags_subject
#print axioms JsProof.Test262.RegExpCopy.Controls.flags_off
#print axioms JsProof.Test262.RegExpCopy.Controls.flags_multiline
#print axioms JsProof.Test262.RegExpCopy.Controls.flags_dot
#print axioms JsProof.Test262.RegExpCopy.Controls.flags_omit
#print axioms JsProof.Test262.RegExpCopy.Controls.flags_void
