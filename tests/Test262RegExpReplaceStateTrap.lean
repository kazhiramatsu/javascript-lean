import Test262RegExpReplaceState
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpReplaceState.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem trap_get : checked r#"var needle={flags:'g',global:true};Object.defineProperty(needle,'exec',{get:function(){throw new Test262Error('trap');}});assert.throws(Test262Error,function(){RegExp.prototype[Symbol.replace].call(needle,'q','v');});assert.sameValue(needle.lastIndex,0);"# = some true := by kernel_rfl

theorem trap_call : checked r#"var needle=/./;needle.exec=function(){throw new Test262Error('trap');};assert.throws(Test262Error,function(){needle[Symbol.replace]('kh','z');});"# = some true := by kernel_rfl

theorem trap_named : checked r#"var fail=function(){throw new Test262Error('trap');};var needle=/./g;Object.defineProperty(needle,'unicode',{get:fail});assert.throws(Test262Error,function(){needle[Symbol.replace]('kh','z');});assert.throws(Test262Error,function(){RegExp.prototype[Symbol.replace].call(needle);});"# = some true := by kernel_rfl

theorem trap_before : checked r#"var needle=/./g;needle.lastIndex=1;Object.defineProperty(needle,'global',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){needle[Symbol.replace]('kh','z');});assert.sameValue(needle.lastIndex,1);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpReplaceState.Controls

#print axioms JsProof.Test262.RegExpReplaceState.Controls.trap_get
#print axioms JsProof.Test262.RegExpReplaceState.Controls.trap_call
#print axioms JsProof.Test262.RegExpReplaceState.Controls.trap_named
#print axioms JsProof.Test262.RegExpReplaceState.Controls.trap_before
