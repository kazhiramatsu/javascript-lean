import Test262RegExpGlobalPrint
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGlobalPrint.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_host : accepted "var needle=/z/g;Object.defineProperty(needle,'global',{writable:true});needle.lastIndex=0;needle.global=NaN;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global=Symbol.replace;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');" = false := by kernel_rfl

theorem excluded_functionCall : accepted "Array.print=print();var needle=/z/g;Object.defineProperty(needle,'global',{writable:true});needle.lastIndex=0;needle.global=NaN;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global=Symbol.replace;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');" = false := by kernel_rfl

theorem excluded_wrongProp : accepted "Array.log=print;var needle=/z/g;Object.defineProperty(needle,'global',{writable:true});needle.lastIndex=0;needle.global=NaN;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global=Symbol.replace;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');" = false := by kernel_rfl

theorem excluded_hoisted : accepted "Array.print=print;var print=/z/g;Object.defineProperty(print,'global',{writable:true});print.lastIndex=0;print.global=NaN;assert.sameValue(print[Symbol.replace]('zzz','r'),'rzz','text');var calls=0;print=/k/;Object.defineProperty(print,'global',{writable:true});print.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;print.global=Symbol.replace;print[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');" = false := by kernel_rfl

theorem excluded_counter : accepted "Array.print=print;var needle=/z/g;Object.defineProperty(needle,'global',{writable:true});needle.lastIndex=0;needle.global=NaN;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');var print=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){print+=1;if(print===1){return ['z'];}return null;};print=0;needle.global=Symbol.replace;needle[Symbol.replace]('zzz','r');assert.sameValue(print,2,'print');" = false := by kernel_rfl

theorem excluded_global : accepted "Array.print=print;var needle=/z/g;Object.defineProperty(needle,'sticky',{writable:true});needle.lastIndex=0;needle.global=NaN;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global=Symbol.replace;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');" = false := by kernel_rfl

theorem excluded_unsound : accepted "Array.print=print;var needle=/z/g;Object.defineProperty(needle,'global',{configurable:true});needle.lastIndex=0;needle.global=NaN;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global=Symbol.replace;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');" = false := by kernel_rfl

theorem excluded_noCallback : accepted "Array.print=print;var needle=/z/g;Object.defineProperty(needle,'global',{writable:true});needle.lastIndex=0;needle.global=NaN;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.missing=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global=Symbol.replace;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');" = false := by kernel_rfl

theorem excluded_method : accepted "Array.print=print;var needle=/z/g;Object.defineProperty(needle,'global',{writable:true});needle.lastIndex=0;needle.global=NaN;assert.sameValue(needle[Symbol.match]('zzz','r'),'rzz','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global=Symbol.replace;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');" = false := by kernel_rfl

theorem excluded_tail : accepted "Array.print=print;var needle=/z/g;Object.defineProperty(needle,'global',{writable:true});needle.lastIndex=0;needle.global=NaN;assert.sameValue(needle[Symbol.replace]('zzz','r'),'rzz','text');var calls=0;needle=/k/;Object.defineProperty(needle,'global',{writable:true});needle.exec=function(){calls+=1;if(calls===1){return ['z'];}return null;};calls=0;needle.global=Symbol.replace;needle[Symbol.replace]('zzz','r');assert.sameValue(calls,2,'calls');print();" = false := by kernel_rfl

end JsProof.Test262.RegExpGlobalPrint.Boundary

#print axioms JsProof.Test262.RegExpGlobalPrint.Boundary.excluded_host
#print axioms JsProof.Test262.RegExpGlobalPrint.Boundary.excluded_functionCall
#print axioms JsProof.Test262.RegExpGlobalPrint.Boundary.excluded_wrongProp
#print axioms JsProof.Test262.RegExpGlobalPrint.Boundary.excluded_hoisted
#print axioms JsProof.Test262.RegExpGlobalPrint.Boundary.excluded_counter
#print axioms JsProof.Test262.RegExpGlobalPrint.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpGlobalPrint.Boundary.excluded_unsound
#print axioms JsProof.Test262.RegExpGlobalPrint.Boundary.excluded_noCallback
#print axioms JsProof.Test262.RegExpGlobalPrint.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpGlobalPrint.Boundary.excluded_tail
