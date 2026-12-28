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

theorem truth_switch : checked r#"var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=NaN;q[Symbol.match]('z');assert.sameValue(visits,1,'calls');q=/k/;q.exec=handler;Object.defineProperty(q,'global',{writable:true});q.global={};visits=0;q[Symbol.match]('z');assert.sameValue(visits,2,'calls');"# = some true := by kernel_rfl

theorem truth_repeat : checked r#"var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=Symbol.match;q[Symbol.match]('z');assert.sameValue(visits,2,'calls');q.global='';visits=0;q[Symbol.match]('z');assert.sameValue(visits,1,'calls');"# = some true := by kernel_rfl

theorem truth_number : checked r#"var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=-0;q[Symbol.match]('z');assert.sameValue(visits,1,'calls');"# = some true := by kernel_rfl

theorem truth_bigint : checked r#"var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=1n;q[Symbol.match]('z');assert.sameValue(visits,2,'calls');"# = some true := by kernel_rfl

theorem truth_nonempty : checked r#"var handler=function(){visits+=1;if(visits===1){return ['part'];}return null;};var q,pad,visits;q=/k/;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=true;q[Symbol.match]('z');assert.sameValue(visits,2,'calls');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpGlobal.Controls

#print axioms JsProof.Test262.RegExpGlobal.Controls.truth_switch
#print axioms JsProof.Test262.RegExpGlobal.Controls.truth_repeat
#print axioms JsProof.Test262.RegExpGlobal.Controls.truth_number
#print axioms JsProof.Test262.RegExpGlobal.Controls.truth_bigint
#print axioms JsProof.Test262.RegExpGlobal.Controls.truth_nonempty
