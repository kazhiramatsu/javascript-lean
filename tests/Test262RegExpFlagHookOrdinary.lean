import Test262RegExpFlagHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagHook.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFlagHook.lexAll s | none
  let c ← RegExpFlagHook.parse ts
  return RegExpFlagHook.check c

theorem all_flags : checked r#"for(var k of ["yg","","g","y"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;return 4;}};assert.sameValue(seen,false);r[Symbol.replace]("");assert.sameValue(seen,!k.includes("g"));}"# = some true := by kernel_rfl
theorem inverted : checked r#"for(var k of ["","gy"]){var r=new RegExp("m",k);var seen=true;r.lastIndex={valueOf(){assert.sameValue(seen,true);seen=false;return 4;}};assert.sameValue(seen,true);r[Symbol.replace]("");assert.sameValue(seen,k.includes("g"));}"# = some true := by kernel_rfl
theorem skipped : checked r#"for(var k of ["g"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,true);seen=true;return 4;}};assert.sameValue(seen,false);r[Symbol.replace]("");assert.sameValue(seen,!k.includes("g"));}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagHook.Ordinary.all_flags
#print axioms JsProof.Test262.RegExpFlagHook.Ordinary.inverted
#print axioms JsProof.Test262.RegExpFlagHook.Ordinary.skipped

end JsProof.Test262.RegExpFlagHook.Ordinary
