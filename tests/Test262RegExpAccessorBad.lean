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

theorem bad_first : checked r#"var obj={};function SentinelError(){}Object.defineProperty(obj,"flags",{get:function(){throw new Test262Error("access");}});Object.defineProperty(obj,"source",{get:function(){throw new SentinelError();}});obj[Symbol.match]=[];assert.throws(Test262Error,function(){new RegExp(obj);});"# = some false := by kernel_rfl

theorem bad_last : checked r#"var obj={};function SentinelError(){}Object.defineProperty(obj,"source",{get:function(){throw new SentinelError();}});Object.defineProperty(obj,"constructor",{get:function(){throw new Test262Error("access");}});obj[Symbol.match]=true;assert.throws(Test262Error,function(){RegExp(obj);});obj[Symbol.match]='x';assert.throws(Test262Error,function(){new RegExp(obj);});"# = some false := by kernel_rfl

theorem bad_flags : checked r#"var obj={};function SentinelError(){}Object.defineProperty(obj,"flags",{get:function(){throw new Test262Error("access");}});obj[Symbol.match]=1;assert.throws(SentinelError,function(){new RegExp(obj);});"# = some false := by kernel_rfl

theorem bad_ctor : checked r#"var obj={};function SentinelError(){}Object.defineProperty(obj,"source",{get:function(){throw new SentinelError();}});Object.defineProperty(obj,"constructor",{get:function(){throw new Test262Error("access");}});obj[Symbol.match]=true;assert.throws(SentinelError,function(){RegExp(obj);});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpAccessor.Controls

#print axioms JsProof.Test262.RegExpAccessor.Controls.bad_first
#print axioms JsProof.Test262.RegExpAccessor.Controls.bad_last
#print axioms JsProof.Test262.RegExpAccessor.Controls.bad_flags
#print axioms JsProof.Test262.RegExpAccessor.Controls.bad_ctor
