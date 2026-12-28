import Test262RegExpGlobal
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGlobal.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_outer : accepted "var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,other;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=false;q[Symbol.match]('z');assert.sameValue(visits,1,'calls');" = false := by kernel_rfl

theorem excluded_body : accepted "var handler=function(){visits+=1;if(other===1){return [''];}return null;};var q,pad,visits;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=false;q[Symbol.match]('z');assert.sameValue(visits,1,'calls');" = false := by kernel_rfl

theorem excluded_keyword : accepted "var handler=function(){arguments+=1;if(arguments===1){return [''];}return null;};var q,pad,arguments;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:true});arguments=0;q.global=false;q[Symbol.match]('z');assert.sameValue(arguments,1,'calls');" = false := by kernel_rfl

theorem excluded_getter : accepted "var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{get:handler});visits=0;q.global=false;q[Symbol.match]('z');assert.sameValue(visits,1,'calls');" = false := by kernel_rfl

theorem excluded_false : accepted "var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:false});visits=0;q.global=false;q[Symbol.match]('z');assert.sameValue(visits,1,'calls');" = false := by kernel_rfl

theorem excluded_symbol : accepted "var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=false;q[Symbol.replace]('z');assert.sameValue(visits,1,'calls');" = false := by kernel_rfl

theorem excluded_loose : accepted "var handler=function(){visits+=1;if(visits==1){return [''];}return null;};var q,pad,visits;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=false;q[Symbol.match]('z');assert.sameValue(visits,1,'calls');" = false := by kernel_rfl

theorem excluded_suffix : accepted "var handler=function(){visits+=1;if(visits===1){return [''];}return null;};var q,pad,visits;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=false;q[Symbol.match]('z');assert.sameValue(visits,1,'calls');0;" = false := by kernel_rfl

theorem excluded_newline : accepted "var handler=function(){visits+=1;if(visits===1){return\n[''];}return null;};var q,pad,visits;q=/k/g;q.exec=handler;Object.defineProperty(q,'global',{writable:true});visits=0;q.global=false;q[Symbol.match]('z');assert.sameValue(visits,1,'calls');" = false := by kernel_rfl

end JsProof.Test262.RegExpGlobal.Boundary

#print axioms JsProof.Test262.RegExpGlobal.Boundary.excluded_outer
#print axioms JsProof.Test262.RegExpGlobal.Boundary.excluded_body
#print axioms JsProof.Test262.RegExpGlobal.Boundary.excluded_keyword
#print axioms JsProof.Test262.RegExpGlobal.Boundary.excluded_getter
#print axioms JsProof.Test262.RegExpGlobal.Boundary.excluded_false
#print axioms JsProof.Test262.RegExpGlobal.Boundary.excluded_symbol
#print axioms JsProof.Test262.RegExpGlobal.Boundary.excluded_loose
#print axioms JsProof.Test262.RegExpGlobal.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpGlobal.Boundary.excluded_newline
