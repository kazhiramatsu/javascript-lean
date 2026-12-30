import Test262RegExpFlagHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagHook.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFlagHook.lexAll s | none
  let c ← RegExpFlagHook.parse ts
  return RegExpFlagHook.check c

theorem before_call : checked r#"for(var k of ["y"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;return 4;}};assert.sameValue(seen,true);r[Symbol.replace]("");assert.sameValue(seen,!k.includes("g"));}"# = some false := by kernel_rfl
theorem unexpected_call : checked r#"for(var k of ["y"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,true);seen=true;return 4;}};assert.sameValue(seen,false);r[Symbol.replace]("");assert.sameValue(seen,!k.includes("g"));}"# = some false := by kernel_rfl
theorem other_query : checked r#"for(var k of ["g"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;return 4;}};assert.sameValue(seen,false);r[Symbol.replace]("");assert.sameValue(seen,!k.includes("y"));}"# = some false := by kernel_rfl
theorem unchanged : checked r#"for(var k of [""]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,false);seen=false;return 4;}};assert.sameValue(seen,false);r[Symbol.replace]("");assert.sameValue(seen,!k.includes("g"));}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagHook.Wrong.before_call
#print axioms JsProof.Test262.RegExpFlagHook.Wrong.unexpected_call
#print axioms JsProof.Test262.RegExpFlagHook.Wrong.other_query
#print axioms JsProof.Test262.RegExpFlagHook.Wrong.unchanged

end JsProof.Test262.RegExpFlagHook.Wrong
