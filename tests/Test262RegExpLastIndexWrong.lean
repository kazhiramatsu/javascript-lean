import Test262RegExpLastIndex
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLastIndex.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_sign : checked r#"var token = /abc/;
verifyProperty(token,"lastIndex",{configurable:false,value:-0,enumerable:false,writable:true,});"# = some false := by kernel_rfl

theorem wrong_value : checked r#"var token = /x/;
verifyProperty(token,"lastIndex",{configurable:false,value:1,enumerable:false,writable:true,});"# = some false := by kernel_rfl

theorem wrong_bigint : checked r#"var token = /x/;
verifyProperty(token,"lastIndex",{configurable:false,value:0n,enumerable:false,writable:true,});"# = some false := by kernel_rfl

theorem wrong_locked : checked r#"var token = /(a)/y;
verifyProperty(token,"lastIndex",{configurable:false,value:0,enumerable:false,writable:false,});"# = some false := by kernel_rfl

theorem wrong_visible : checked r#"var token = /(a)/y;
verifyProperty(token,"lastIndex",{configurable:false,value:0,enumerable:true,writable:true,});"# = some false := by kernel_rfl

theorem wrong_delete : checked r#"var token = /(a)/y;
verifyProperty(token,"lastIndex",{configurable:true,value:0,enumerable:false,writable:true,});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpLastIndex.Controls

#print axioms JsProof.Test262.RegExpLastIndex.Controls.wrong_sign
#print axioms JsProof.Test262.RegExpLastIndex.Controls.wrong_value
#print axioms JsProof.Test262.RegExpLastIndex.Controls.wrong_bigint
#print axioms JsProof.Test262.RegExpLastIndex.Controls.wrong_locked
#print axioms JsProof.Test262.RegExpLastIndex.Controls.wrong_visible
#print axioms JsProof.Test262.RegExpLastIndex.Controls.wrong_delete
