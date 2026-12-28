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

theorem field_source : checked r#"var obj={};function SentinelError(){}Object.defineProperty(obj,"source",{get:function(){throw new SentinelError();}});Object.defineProperty(obj,"flags",{get:function(){throw new Test262Error("access");}});obj[Symbol.match]=[];assert.throws(SentinelError,function(){new RegExp(obj);});"# = some true := by kernel_rfl

theorem field_flags : checked r#"var obj={};Object.defineProperty(obj,"flags",{get:function(){throw new Test262Error("access");}});obj[Symbol.match]=true;assert.throws(Test262Error,function(){new RegExp(obj);});"# = some true := by kernel_rfl

theorem field_reverse : checked r#"var obj={};function SentinelError(){}Object.defineProperty(obj,"flags",{get:function(){throw new Test262Error("access");}});Object.defineProperty(obj,"source",{get:function(){throw new SentinelError();}});obj[Symbol.match]=Symbol();assert.throws(SentinelError,function(){new RegExp(obj);});"# = some true := by kernel_rfl

theorem field_late : checked r#"var obj={};function SentinelError(){}Object.defineProperty(obj,"flags",{get:function(){throw new SentinelError();}});obj[Symbol.match]=true;assert.throws(SentinelError,function(){new RegExp(obj);});obj[Symbol.match]='x';assert.throws(SentinelError,function(){new RegExp(obj);});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpAccessor.Controls

#print axioms JsProof.Test262.RegExpAccessor.Controls.field_source
#print axioms JsProof.Test262.RegExpAccessor.Controls.field_flags
#print axioms JsProof.Test262.RegExpAccessor.Controls.field_reverse
#print axioms JsProof.Test262.RegExpAccessor.Controls.field_late
