import Test262RegExpFlagHook
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagHook.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpFlagHook.lexAll s | return false
  return (RegExpFlagHook.parse ts).isSome

theorem excluded_duplicate : admitted r#"for(var k of ["gg"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;return 4;}};assert.sameValue(seen,false);r[Symbol.replace]("");assert.sameValue(seen,!k.includes("g"));}"# = false := by kernel_rfl
theorem excluded_line : admitted r#"for(var k of ["y"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;return
4;}};assert.sameValue(seen,false);r[Symbol.replace]("");assert.sameValue(seen,!k.includes("g"));}"# = false := by kernel_rfl
theorem excluded_object : admitted r#"for(var k of ["y"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(k){assert.sameValue(seen,false);seen=true;return 4;}};assert.sameValue(seen,false);r[Symbol.replace]("");assert.sameValue(seen,!k.includes("g"));}"# = false := by kernel_rfl
theorem excluded_nonempty : admitted r#"for(var k of ["y"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;return 4;}};assert.sameValue(seen,false);r[Symbol.replace]("m");assert.sameValue(seen,!k.includes("g"));}"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"for(var k of ["y"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;return 4;}};assert.sameValue(seen,false);r[Symbol.replace]("");assert.sameValue(seen,!seen.includes("g"));}"# = false := by kernel_rfl
theorem excluded_argument : admitted r#"for(var k of ["y"]){var r=new RegExp("m",r);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;return 4;}};assert.sameValue(seen,false);r[Symbol.replace]("");assert.sameValue(seen,!k.includes("g"));}"# = false := by kernel_rfl
theorem excluded_method : admitted r#"for(var k of ["y"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,false);seen=true;return 4;}};assert.sameValue(seen,false);r[Symbol.match]("");assert.sameValue(seen,!k.includes("g"));}"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"for(var k of ["y"]){var r=new RegExp("m",k);var seen=false;r.lastIndex={valueOf(){assert.sameValue(seen,false);seen=!seen;return 4;}};assert.sameValue(seen,false);r[Symbol.replace]("");assert.sameValue(seen,!k.includes("g"));}"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagHook.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpFlagHook.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpFlagHook.Boundary.excluded_object
#print axioms JsProof.Test262.RegExpFlagHook.Boundary.excluded_nonempty
#print axioms JsProof.Test262.RegExpFlagHook.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpFlagHook.Boundary.excluded_argument
#print axioms JsProof.Test262.RegExpFlagHook.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpFlagHook.Boundary.excluded_computed

end JsProof.Test262.RegExpFlagHook.Boundary
