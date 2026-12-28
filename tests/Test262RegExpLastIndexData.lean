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

theorem data_sticky : checked r#"var token = /(a)/y;
verifyProperty(token,"lastIndex",{configurable:false,value:0,enumerable:false,writable:true,});"# = some true := by kernel_rfl

theorem data_positive : checked r#"var token = /q/mg;
verifyProperty(token,"lastIndex",{configurable:false,value:+0,enumerable:false,writable:true,});"# = some true := by kernel_rfl

theorem data_constructor : checked r#"var token = new RegExp("", "s");
verifyProperty(token,"lastIndex",{configurable:false,value:0,enumerable:false,writable:true,});"# = some true := by kernel_rfl

theorem data_literal : checked r#"var token = /(?:)/;
verifyProperty(token,"lastIndex",{configurable:false,value:0,enumerable:false,writable:true});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLastIndex.Controls

#print axioms JsProof.Test262.RegExpLastIndex.Controls.data_sticky
#print axioms JsProof.Test262.RegExpLastIndex.Controls.data_positive
#print axioms JsProof.Test262.RegExpLastIndex.Controls.data_constructor
#print axioms JsProof.Test262.RegExpLastIndex.Controls.data_literal
