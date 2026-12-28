import Test262RegExpGlobal
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpGlobal.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_null : checked r#"var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=null;q[Symbol.match]('z');assert.sameValue(visits,2,'calls');"# = some false := by kernel_rfl

theorem bad_object : checked r#"var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global={};q[Symbol.match]('z');assert.sameValue(visits,1,'calls');"# = some false := by kernel_rfl

theorem bad_flag : checked r#"var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=false;q[Symbol.match]('z');assert.sameValue(visits,2,'calls');"# = some false := by kernel_rfl

theorem bad_repeat : checked r#"var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=1;q[Symbol.match]('z');assert.sameValue(visits,2,'calls');visits=0;q.global=undefined;q[Symbol.match]('z');assert.sameValue(visits,2,'calls');"# = some false := by kernel_rfl

theorem bad_count : checked r#"var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global='abc';q[Symbol.match]('z');assert.sameValue(visits,3,'calls');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpGlobal.Controls

#print axioms JsProof.Test262.RegExpGlobal.Controls.bad_null
#print axioms JsProof.Test262.RegExpGlobal.Controls.bad_object
#print axioms JsProof.Test262.RegExpGlobal.Controls.bad_flag
#print axioms JsProof.Test262.RegExpGlobal.Controls.bad_repeat
#print axioms JsProof.Test262.RegExpGlobal.Controls.bad_count
