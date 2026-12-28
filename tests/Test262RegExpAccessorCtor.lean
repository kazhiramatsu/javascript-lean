import Test262RegExpAccessor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpAccessor.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem ctor_inline : checked r#"var obj=Object.defineProperty({},"constructor",{get:function(){throw new Test262Error("access");}});obj[Symbol.match]=Symbol()
assert.throws(Test262Error,function(){RegExp(obj);});"# = some true := by kernel_rfl

theorem ctor_custom : checked r#"var obj={};function SentinelError(){}Object.defineProperty(obj,"constructor",{get:function(){throw new SentinelError();}});obj[Symbol.match]='x';assert.throws(SentinelError,function(){RegExp(obj);});"# = some true := by kernel_rfl

theorem ctor_repeat : checked r#"var obj=Object.defineProperty({},"constructor",{get:function(){throw new Test262Error("access");}});obj[Symbol.match]=[];assert.throws(Test262Error,function(){RegExp(obj);});obj[Symbol.match]=32;assert.throws(Test262Error,function(){RegExp(obj);});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpAccessor.Controls

#print axioms JsProof.Test262.RegExpAccessor.Controls.ctor_inline
#print axioms JsProof.Test262.RegExpAccessor.Controls.ctor_custom
#print axioms JsProof.Test262.RegExpAccessor.Controls.ctor_repeat
