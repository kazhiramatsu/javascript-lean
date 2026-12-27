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

theorem boxed_right : checked r#"var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);"# = some true := by kernel_rfl

theorem boxed_undefined : checked r#"var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return undefined;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,undefined);assert.sameValue(count,1);"# = some true := by kernel_rfl

theorem boxed_this : diagnostic r#"var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,boxed);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);"# = some ((JsProof.bytes "pattern").map Char.toNat,0,0) := by kernel_rfl

theorem boxed_receiver : checked r#"var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,swap,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);"# = some false := by kernel_rfl

theorem boxed_replacement : checked r#"var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,boxed,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);"# = some false := by kernel_rfl

theorem boxed_result : checked r#"var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,'11');assert.sameValue(count,1);"# = some false := by kernel_rfl

end JsProof.Test262.StringReplacer.Controls

#print axioms JsProof.Test262.StringReplacer.failure_not_normal
#print axioms JsProof.Test262.StringReplacer.conflict
#print axioms JsProof.Test262.StringReplacer.escaped
#print axioms JsProof.Test262.StringReplacer.diagnosed
#print axioms JsProof.Test262.StringReplacer.diagnostic_sound
#print axioms JsProof.Test262.StringReplacer.Controls.boxed_right
#print axioms JsProof.Test262.StringReplacer.Controls.boxed_undefined
#print axioms JsProof.Test262.StringReplacer.Controls.boxed_this
#print axioms JsProof.Test262.StringReplacer.Controls.boxed_receiver
#print axioms JsProof.Test262.StringReplacer.Controls.boxed_replacement
#print axioms JsProof.Test262.StringReplacer.Controls.boxed_result
