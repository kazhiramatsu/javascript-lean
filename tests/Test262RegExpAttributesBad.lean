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

theorem bad_late : checked r#"var m=/x/g;var seen=0;Object.defineProperty(m,'exec',{get:function(){seen+=1;Object.defineProperty(m,'lastIndex',{writable:false});}});assert.throws(TypeError,function(){m[Symbol.match]('ax');});assert.sameValue(seen,0);"# = some false := by kernel_rfl

theorem bad_global : checked r#"var m=/x/g;Object.defineProperty(m,'global',{value:false});m[Symbol.match]('ax');assert.sameValue(m.lastIndex,0);"# = some false := by kernel_rfl

theorem bad_offset : checked r#"var m=/x/y;m.lastIndex={valueOf:function(){throw new Test262Error();}};assert.throws(TypeError,function(){m[Symbol.match]('ax');});"# = some false := by kernel_rfl

theorem bad_ordinary : checked r#"var m={flags:'g',global:true};Object.defineProperty(m,'exec',{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){RegExp.prototype[Symbol.match].call(m,'x');});assert.sameValue(m.lastIndex,undefined);"# = some false := by kernel_rfl

theorem bad_identity : checked r#"var m=/x/;var v;m.exec=function(){return v;};var w={};v={};assert.sameValue(m[Symbol.match]('ax'),w);"# = some false := by kernel_rfl

theorem bad_error : checked r#"var m=/x/;var v;m.exec=function(){return v;};v={};assert.throws(TypeError,function(){m[Symbol.match]('ax');});"# = some false := by kernel_rfl

theorem bad_type : checked r#"var m=/x/;var v;m.exec=function(){return v;};assert.sameValue(typeof m[Symbol.match],'object');v=1;assert.throws(TypeError,function(){m[Symbol.match]('ax');});"# = some false := by kernel_rfl

end JsProof.Test262.RegExpAttributes.Controls

#print axioms JsProof.Test262.RegExpAttributes.Controls.bad_late
#print axioms JsProof.Test262.RegExpAttributes.Controls.bad_global
#print axioms JsProof.Test262.RegExpAttributes.Controls.bad_offset
#print axioms JsProof.Test262.RegExpAttributes.Controls.bad_ordinary
#print axioms JsProof.Test262.RegExpAttributes.Controls.bad_identity
#print axioms JsProof.Test262.RegExpAttributes.Controls.bad_error
#print axioms JsProof.Test262.RegExpAttributes.Controls.bad_type
