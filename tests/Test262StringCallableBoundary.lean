import Test262StringCallable
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCallable.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_alias : accepted "var n=0;var fn=function(){n+=1;return 'j';};var n=0;Object.defineProperty(fn,'toString',{value:function(){n++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(n,0);assert.sameValue(out,'jyj');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Object=0;var fn=function(){Object+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(Object,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');" = false := by kernel_rfl

theorem excluded_key : accepted "var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'valueOf',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');" = false := by kernel_rfl

theorem excluded_fn : accepted "var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(n,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');" = false := by kernel_rfl

theorem excluded_use : accepted "var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',p);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');" = false := by kernel_rfl

theorem excluded_wrong_count : accepted "var n=0;var fn=function(){p+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');" = false := by kernel_rfl

theorem excluded_wrong_throw : accepted "var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){n++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');" = false := by kernel_rfl

theorem excluded_count_init : accepted "var n=1;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');" = false := by kernel_rfl

theorem excluded_reason : accepted "var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw\n'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');" = false := by kernel_rfl

theorem excluded_tick : accepted "var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p\n++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');" = false := by kernel_rfl

theorem excluded_args : accepted "var n=0;var fn=function(p){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');" = false := by kernel_rfl

theorem excluded_result : accepted "var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(fn,'jyj');" = false := by kernel_rfl

theorem excluded_tail : accepted "var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');o();" = false := by kernel_rfl

end JsProof.Test262.StringCallable.Boundary

#print axioms JsProof.Test262.StringCallable.Boundary.excluded_alias
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_key
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_fn
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_use
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_wrong_count
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_wrong_throw
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_count_init
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_reason
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_tick
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_args
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_result
#print axioms JsProof.Test262.StringCallable.Boundary.excluded_tail
