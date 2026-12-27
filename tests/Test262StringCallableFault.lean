import Test262StringCallable
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCallable.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem fault_poison : checked r#"var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,1);assert.sameValue(out,'jyj');"# = some false := by kernel_rfl

theorem fault_count : checked r#"var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,1);assert.sameValue(p,0);assert.sameValue(out,'jyj');"# = some false := by kernel_rfl

theorem fault_result : checked r#"var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'j');"# = some false := by kernel_rfl

theorem fault_once : checked r#"var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replace('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');"# = some false := by kernel_rfl

theorem fault_expansion : checked r#"var n=0;var fn=function(){n+=1;return '$&';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='aba'. replaceAll('a',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'aba');"# = some false := by kernel_rfl

end JsProof.Test262.StringCallable.Controls

#print axioms JsProof.Test262.StringCallable.Controls.fault_poison
#print axioms JsProof.Test262.StringCallable.Controls.fault_count
#print axioms JsProof.Test262.StringCallable.Controls.fault_result
#print axioms JsProof.Test262.StringCallable.Controls.fault_once
#print axioms JsProof.Test262.StringCallable.Controls.fault_expansion
