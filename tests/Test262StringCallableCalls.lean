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

theorem calls_pairs : checked r#"var n=0;var fn=function(){n+=1;return 'j';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='wxywx'. replaceAll('wx',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'jyj');"# = some true := by kernel_rfl

theorem calls_ordinary : checked r#"var n=0;var fn=function(){n+=1;return 'X';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='aaa'. replace('a',fn);assert.sameValue(n,1);assert.sameValue(p,0);assert.sameValue(out,'Xaa');"# = some true := by kernel_rfl

theorem calls_overlap : checked r#"var n=0;var fn=function(){n+=1;return 'v';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='rrr'. replaceAll('rr',fn);assert.sameValue(n,1);assert.sameValue(p,0);assert.sameValue(out,'vr');"# = some true := by kernel_rfl

theorem calls_empty : checked r#"var n=0;var fn=function(){n+=1;return '#';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='abc'. replaceAll('',fn);assert.sameValue(n,4);assert.sameValue(p,0);assert.sameValue(out,'#a#b#c#');"# = some true := by kernel_rfl

theorem calls_none : checked r#"var n=0;var fn=function(){n+=1;return 'x';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='abc'. replaceAll('x',fn);assert.sameValue(n,0);assert.sameValue(p,0);assert.sameValue(out,'abc');"# = some true := by kernel_rfl

theorem calls_literal : checked r#"var n=0;var fn=function(){n+=1;return '$&';};var p=0;Object.defineProperty(fn,'toString',{value:function(){p++;throw 'conversion';}});var out='aba'. replaceAll('a',fn);assert.sameValue(n,2);assert.sameValue(p,0);assert.sameValue(out,'$&b$&');"# = some true := by kernel_rfl

end JsProof.Test262.StringCallable.Controls

#print axioms JsProof.Test262.StringCallable.Controls.calls_pairs
#print axioms JsProof.Test262.StringCallable.Controls.calls_ordinary
#print axioms JsProof.Test262.StringCallable.Controls.calls_overlap
#print axioms JsProof.Test262.StringCallable.Controls.calls_empty
#print axioms JsProof.Test262.StringCallable.Controls.calls_none
#print axioms JsProof.Test262.StringCallable.Controls.calls_literal
