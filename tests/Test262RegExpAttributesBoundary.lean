import Test262RegExpAttributes
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpAttributes.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var Object={};var m=/x/g;Object.defineProperty(m,'global',{value:false});m[Symbol.match]('ax');assert.sameValue(m.lastIndex,2);" = false := by kernel_rfl

theorem excluded_setter : accepted "var f=function(){throw new Test262Error();};var m=/x/;var w=/x/g;Object.defineProperty(m,'unicode',{set:f});Object.defineProperty(w,'unicode',{get:f});assert.throws(Test262Error,function(){m[Symbol.match]('ax');});" = false := by kernel_rfl

theorem excluded_conflict : accepted "var f=function(){throw new Test262Error();};var m=/x/;var w=/x/g;Object.defineProperty(m,'unicode',{get:f,value:false});Object.defineProperty(w,'unicode',{get:f});assert.throws(Test262Error,function(){m[Symbol.match]('ax');});" = false := by kernel_rfl

theorem excluded_prototype : accepted "var f=function(){throw new Test262Error();};var m=/x/;var w=/x/g;Object.defineProperty(m,'__proto__',{get:f});Object.defineProperty(w,'unicode',{get:f});assert.throws(Test262Error,function(){m[Symbol.match]('ax');});" = false := by kernel_rfl

theorem excluded_full : accepted "var f=function(){throw new Test262Error();};var m=/x/;var w=/x/g;Object.defineProperty(m,'unicode',{get:f});Object.defineProperty(w,'unicode',{get:f});assert.throws(Test262Error,function(){m[Symbol.match]('ax');});f(0,1);" = false := by kernel_rfl

theorem excluded_line : accepted "var f=function(){throw\nnew Test262Error();};var m=/x/;var w=/x/g;Object.defineProperty(m,'unicode',{get:f});Object.defineProperty(w,'unicode',{get:f});assert.throws(Test262Error,function(){m[Symbol.match]('ax');});" = false := by kernel_rfl

theorem excluded_expr : accepted "var m=/x/;var v;m.exec=function(){return v;};v=Symbol.search;assert.throws(TypeError,function(){m[Symbol.match]('ax');});" = false := by kernel_rfl

theorem excluded_other : accepted "var m=/x/;var v;m.exec=function(){return v;};v=Symbol.match;assert.throws(TypeError,function(){m[Symbol.search]('ax');});" = false := by kernel_rfl

theorem excluded_truncated : accepted "var m=/x/g;var seen=0;Object.defineProperty(m,'exec',{get:function(){seen+=1;Object.defineProperty(m,'lastIndex',{writable:false});}});assert.throws(TypeError,function(){m[Symbol.match]('ax');}" = false := by kernel_rfl

end JsProof.Test262.RegExpAttributes.Boundary

#print axioms JsProof.Test262.RegExpAttributes.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpAttributes.Boundary.excluded_setter
#print axioms JsProof.Test262.RegExpAttributes.Boundary.excluded_conflict
#print axioms JsProof.Test262.RegExpAttributes.Boundary.excluded_prototype
#print axioms JsProof.Test262.RegExpAttributes.Boundary.excluded_full
#print axioms JsProof.Test262.RegExpAttributes.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpAttributes.Boundary.excluded_expr
#print axioms JsProof.Test262.RegExpAttributes.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpAttributes.Boundary.excluded_truncated
