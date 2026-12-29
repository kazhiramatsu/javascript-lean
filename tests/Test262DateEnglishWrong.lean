import Test262DateEnglish
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateEnglish.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateEnglish.lexAll s | none
  let c ← DateEnglish.parse ts
  return DateEnglish.check c

theorem weekday : checked r#"assert.sameValue("Fri, 01 Jan 1970 00:00:00 GMT", (new Date("1970-01-01T00:00Z")).toUTCString());
"# = some false := by kernel_rfl
theorem ordinal : checked r#"assert.sameValue("Tue, 28 Feb 2000 03:04:05 GMT", (new Date("2000-02-29T03:04:05Z")).toUTCString());
"# = some false := by kernel_rfl
theorem month : checked r#"assert.sameValue("Wed, 31 Nov 1969 23:59:59 GMT", (new Date("1969-12-31T23:59:59.999Z")).toUTCString());
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateEnglish.Wrong.weekday
#print axioms JsProof.Test262.DateEnglish.Wrong.ordinal
#print axioms JsProof.Test262.DateEnglish.Wrong.month

end JsProof.Test262.DateEnglish.Wrong
