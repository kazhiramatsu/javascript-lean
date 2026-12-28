import Test262RegExpAttributes
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpAttributes.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem define_late : checked r#"var m=/x/g;var seen=0;Object.defineProperty(m,'exec',{get:function(){seen+=1;Object.defineProperty(m,'lastIndex',{writable:false});}});assert.throws(TypeError,function(){m[Symbol.match]('ax');});assert.sameValue(seen,1);"# = some true := by kernel_rfl

theorem define_global : checked r#"var m=/x/g;Object.defineProperty(m,'global',{value:false});m[Symbol.match]('ax');assert.sameValue(m.lastIndex,2);"# = some true := by kernel_rfl

theorem define_unicode : checked r#"var f=function(){throw new Test262Error();};var m=/x/;var w=/x/g;Object.defineProperty(m,'unicode',{get:f});Object.defineProperty(w,'unicode',{get:f});assert.throws(Test262Error,function(){m[Symbol.match]('ax');});assert.throws(Test262Error,function(){w[Symbol.match]('a');});"# = some true := by kernel_rfl

theorem define_offset : checked r#"var m=/x/y;m.lastIndex={valueOf:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){m[Symbol.match]('ax');});"# = some true := by kernel_rfl

theorem define_ordinary : checked r#"var m={flags:'g',global:true};Object.defineProperty(m,'exec',{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){RegExp.prototype[Symbol.match].call(m,'x');});assert.sameValue(m.lastIndex,0);"# = some true := by kernel_rfl

theorem define_early : checked r#"var m=/x/;Object.defineProperty(m,'global',{get(){throw new Test262Error();}});assert.throws(Test262Error,function(){m[Symbol.match]('ax');});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpAttributes.Controls

#print axioms JsProof.Test262.RegExpAttributes.Controls.define_late
#print axioms JsProof.Test262.RegExpAttributes.Controls.define_global
#print axioms JsProof.Test262.RegExpAttributes.Controls.define_unicode
#print axioms JsProof.Test262.RegExpAttributes.Controls.define_offset
#print axioms JsProof.Test262.RegExpAttributes.Controls.define_ordinary
#print axioms JsProof.Test262.RegExpAttributes.Controls.define_early
