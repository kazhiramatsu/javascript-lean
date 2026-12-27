import Test262StringReplacer
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplacer.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem direct_plain : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,both,'receiver');assert.sameValue(sub,both,'substitution');assert.sameValue(arguments.length,2);count+=1;return 'ok';}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var uses=0;var both={toString(){uses++;throw 'denied';}};var result=both.replaceAll(rx,both);assert.sameValue(result,'ok');assert.sameValue(count,1);assert.sameValue(uses,0);" = false := by kernel_rfl

theorem shadow : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,boxed){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);" = false := by kernel_rfl

theorem shadow_args : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,arguments){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);" = false := by kernel_rfl

theorem shadow_outer : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,assert,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var assert=new String('abc');var swap={};var result=assert.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);" = false := by kernel_rfl

theorem unknown : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,free,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);" = false := by kernel_rfl

theorem wrong_target : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(swap,swap);assert.sameValue(result,11);assert.sameValue(count,1);" = false := by kernel_rfl

theorem wrong_hook : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.match,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);" = false := by kernel_rfl

theorem indices : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments[0],2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);" = false := by kernel_rfl

theorem extra_call : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);boxed.replaceAll(rx,swap);" = false := by kernel_rfl

theorem writable : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{writable:true,value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);" = false := by kernel_rfl

theorem missing : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);" = false := by kernel_rfl

theorem nonliteral : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 'a'+11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);" = false := by kernel_rfl

theorem nl : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,both,'receiver');assert.sameValue(sub,both,'substitution');assert.sameValue(arguments.length,2);count+=1;return\n'ok';}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var uses=0;var both={toString(){uses++;throw 'denied';}};var result='x'.replaceAll.call(both,rx,both);assert.sameValue(result,'ok');assert.sameValue(count,1);assert.sameValue(uses,0);" = false := by kernel_rfl

theorem duplicateFlag : accepted "var count=0;var rx=/q/gg;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,boxed,'receiver');assert.sameValue(sub,swap,'substitution');assert.sameValue(arguments.length,2);count+=1;return 11;}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var boxed=new String('abc');var swap={};var result=boxed.replaceAll(rx,swap);assert.sameValue(result,11);assert.sameValue(count,1);" = false := by kernel_rfl

theorem counter : accepted "var count=0;var rx=/q/ig;Object.defineProperty(rx,Symbol.replace,{value:function(item,sub){assert.sameValue(this,rx);assert.sameValue(item,both,'receiver');assert.sameValue(sub,both,'substitution');assert.sameValue(arguments.length,2);count+=1;return 'ok';}});Object.defineProperty(rx,'toString',{value:function(){throw 'pattern'}});var uses=0;var both={toString(){count++;throw 'denied';}};var result='x'.replaceAll.call(both,rx,both);assert.sameValue(result,'ok');assert.sameValue(count,1);assert.sameValue(uses,0);" = false := by kernel_rfl

end JsProof.Test262.StringReplacer.Boundary

#print axioms JsProof.Test262.StringReplacer.Boundary.direct_plain
#print axioms JsProof.Test262.StringReplacer.Boundary.shadow
#print axioms JsProof.Test262.StringReplacer.Boundary.shadow_args
#print axioms JsProof.Test262.StringReplacer.Boundary.shadow_outer
#print axioms JsProof.Test262.StringReplacer.Boundary.unknown
#print axioms JsProof.Test262.StringReplacer.Boundary.wrong_target
#print axioms JsProof.Test262.StringReplacer.Boundary.wrong_hook
#print axioms JsProof.Test262.StringReplacer.Boundary.indices
#print axioms JsProof.Test262.StringReplacer.Boundary.extra_call
#print axioms JsProof.Test262.StringReplacer.Boundary.writable
#print axioms JsProof.Test262.StringReplacer.Boundary.missing
#print axioms JsProof.Test262.StringReplacer.Boundary.nonliteral
#print axioms JsProof.Test262.StringReplacer.Boundary.nl
#print axioms JsProof.Test262.StringReplacer.Boundary.duplicateFlag
#print axioms JsProof.Test262.StringReplacer.Boundary.counter
