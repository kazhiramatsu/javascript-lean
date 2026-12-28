import Test262RegExpGlobalPrint
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpGlobalPrint.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem host_symbol : checked r#"Array.print=print;var needle=/z/g;Object.defineProperty(needle,'global',{writable:true});needle.lastIndex=0;needle.global=NaN;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global=Symbol.replace;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');"# = some true := by kernel_rfl

theorem host_object : checked r#"Array.print=print;var needle=/z/g;Object.defineProperty(needle,'global',{writable:true});needle.lastIndex=0;needle.global='';assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global={};needle[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');"# = some true := by kernel_rfl

theorem host_many : checked r#"Array.print=print;var needle=/z/g;Object.defineProperty(needle,'global',{writable:true});needle.lastIndex=0;needle.global=null;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');needle.lastIndex=0;needle.global=false;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global=88;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');calls=0;needle.global=0;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,1,'calls');"# = some true := by kernel_rfl

theorem host_inverse : checked r#"Array.print=print;var needle=/z/g;Object.defineProperty(needle,'global',{writable:true});needle.lastIndex=0;needle.global=true;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rrr','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global=undefined;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,1,'calls');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpGlobalPrint.Controls

#print axioms JsProof.Test262.RegExpGlobalPrint.Controls.host_symbol
#print axioms JsProof.Test262.RegExpGlobalPrint.Controls.host_object
#print axioms JsProof.Test262.RegExpGlobalPrint.Controls.host_many
#print axioms JsProof.Test262.RegExpGlobalPrint.Controls.host_inverse
