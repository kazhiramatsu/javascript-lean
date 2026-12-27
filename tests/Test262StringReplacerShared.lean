import Test262StringReplacerFormat
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringReplacer.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem shared_right : checked r#"var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,both,'receiver');assert.sameValue(sub,both,'substitution');assert.sameValue(arguments.length,2);count+=1;return 'ok';}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var uses=0;var both={toString(){uses++;throw 'denied';}};var result='x'.replaceAll.call(both,rx,both);assert.sameValue(result,'ok');assert.sameValue(count,1);assert.sameValue(uses,0);"# = some true := by kernel_rfl

theorem shared_counter : checked r#"var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,both,'receiver');assert.sameValue(sub,both,'substitution');assert.sameValue(arguments.length,2);count+=1;return 'ok';}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var uses=0;var both={toString(){uses++;throw 'denied';}};var result='x'.replaceAll.call(both,rx,both);assert.sameValue(result,'ok');assert.sameValue(count,1);assert.sameValue(uses,1);"# = some false := by kernel_rfl

theorem shared_length : checked r#"var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,both,'receiver');assert.sameValue(sub,both,'substitution');assert.sameValue(arguments.length,3);count+=1;return 'ok';}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var uses=0;var both={toString(){uses++;throw 'denied';}};var result='x'.replaceAll.call(both,rx,both);assert.sameValue(result,'ok');assert.sameValue(count,1);assert.sameValue(uses,0);"# = some false := by kernel_rfl

theorem shared_call : checked r#"var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,both,'receiver');assert.sameValue(sub,both,'substitution');assert.sameValue(arguments.length,2);count+=1;return 'ok';}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var uses=0;var both={toString(){uses++;throw 'denied';}};var result='x'.replaceAll.call(both,rx,both);assert.sameValue(result,'ok');assert.sameValue(count,0);assert.sameValue(uses,0);"# = some false := by kernel_rfl

theorem shared_symbol : diagnostic r#"var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,rx,'receiver');assert.sameValue(sub,both,'substitution');assert.sameValue(arguments.length,2);count+=1;return 'ok';}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var uses=0;var both={toString(){uses++;throw 'denied';}};var result='x'.replaceAll.call(both,rx,both);assert.sameValue(result,'ok');assert.sameValue(count,1);assert.sameValue(uses,0);"# = some ((JsProof.bytes "denied").map Char.toNat,1,0) := by kernel_rfl

end JsProof.Test262.StringReplacer.Controls

#print axioms JsProof.Test262.StringReplacer.Controls.shared_right
#print axioms JsProof.Test262.StringReplacer.Controls.shared_counter
#print axioms JsProof.Test262.StringReplacer.Controls.shared_length
#print axioms JsProof.Test262.StringReplacer.Controls.shared_call
#print axioms JsProof.Test262.StringReplacer.Controls.shared_symbol
