import Test262RegExpSubstitution
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSubstitution.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_count : checked r#"assert.sameValue(/(t)/[Symbol.replace]("t", "$10"), "$10");"# = some false := by kernel_rfl

theorem bad_missing : checked r#"assert.sameValue(/r(t)?/[Symbol.replace]("r", "$1"), "undefined");"# = some false := by kernel_rfl

theorem bad_dollar : checked r#"assert.sameValue(/x/[Symbol.replace]("x", "$$&"), "x");"# = some false := by kernel_rfl

theorem bad_overlap : checked r#"assert.sameValue(/(ab)/g[Symbol.replace]("bab", "$1"), "babab");"# = some false := by kernel_rfl

theorem bad_failed : checked r#"var part={toString:function(){throw new Test262Error();}};assert.throws(TypeError,function(){/v/[Symbol.replace]('k',part);});"# = some false := by kernel_rfl

theorem bad_extra : checked r#"assert.sameValue(/z/[Symbol.replace]("abcd", "$`"), "abcd");assert.sameValue(/q/g[Symbol.replace]("pqq", "r"), "prq");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSubstitution.Controls

#print axioms JsProof.Test262.RegExpSubstitution.Controls.bad_count
#print axioms JsProof.Test262.RegExpSubstitution.Controls.bad_missing
#print axioms JsProof.Test262.RegExpSubstitution.Controls.bad_dollar
#print axioms JsProof.Test262.RegExpSubstitution.Controls.bad_overlap
#print axioms JsProof.Test262.RegExpSubstitution.Controls.bad_failed
#print axioms JsProof.Test262.RegExpSubstitution.Controls.bad_extra
