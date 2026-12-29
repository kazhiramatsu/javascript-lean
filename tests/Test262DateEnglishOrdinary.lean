import Test262DateEnglish
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateEnglish.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateEnglish.lexAll s | none
  let c ← DateEnglish.parse ts
  return DateEnglish.check c

theorem rollover : checked r#"assert.sameValue("Thu, 01 Jan 1970 00:00:00 GMT", (new Date("1970-01-01T00:00Z")).toUTCString());
assert.sameValue("Wed, 31 Dec 1969 23:59:59 GMT", (new Date("1969-12-31T23:59:59.999Z")).toUTCString());
assert.sameValue("Tue, 29 Feb 2000 03:04:05 GMT", (new Date("2000-02-29T03:04:05Z")).toUTCString());
assert.sameValue("Fri, 01 Mar 2024 12:34:56 GMT", (new Date("2024-03-01T12:34:56Z")).toUTCString());
"# = some true := by kernel_rfl
theorem precise : checked r#"assert.sameValue("Wed, 31 Dec 1969 23:59:59 GMT", (new Date("1969-12-31T23:59:59.999Z")).toUTCString());
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateEnglish.Ordinary.rollover
#print axioms JsProof.Test262.DateEnglish.Ordinary.precise

end JsProof.Test262.DateEnglish.Ordinary
