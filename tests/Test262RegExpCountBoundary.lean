import Test262RegExpCount
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCount.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_prefix : accepted "var n=0;var start={valueOf:function(){++n;return 7;}};var re=/b/;re.lastIndex=start;var m=re.exec('ab');assert.notSameValue(m,null);assert.sameValue(m.length,1);assert.sameValue(m[0],'b');assert.sameValue(re.lastIndex,start);assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_line : accepted "var n=0;var start={valueOf:function(){n\n++;return 7;}};var re=/b/;re.lastIndex=start;var m=re.exec('ab');assert.notSameValue(m,null);assert.sameValue(m.length,1);assert.sameValue(m[0],'b');assert.sameValue(re.lastIndex,start);assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_update : accepted "var n=0;var start={valueOf:function(){m++;return 7;}};var re=/b/;re.lastIndex=start;var m=re.exec('ab');assert.notSameValue(m,null);assert.sameValue(m.length,1);assert.sameValue(m[0],'b');assert.sameValue(re.lastIndex,start);assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_helper : accepted "var n;var m;var re=/ab/g;function set(k){re.lastIndex={valueOf:function(){n++;return k;}};n=0;}reset(8);m=re.exec('aba');assert.sameValue(m,null);assert.sameValue(re.lastIndex,0);assert.sameValue(n,1);set(-2);m=re.exec('xab');assert.sameValue(m.length,1);assert.sameValue(m[0],'ab');assert.sameValue(re.lastIndex,3);assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var n;var m;var re=/ab/g;function set(n){re.lastIndex={valueOf:function(){n++;return k;}};n=0;}set(8);m=re.exec('aba');assert.sameValue(m,null);assert.sameValue(re.lastIndex,0);assert.sameValue(n,1);set(-2);m=re.exec('xab');assert.sameValue(m.length,1);assert.sameValue(m[0],'ab');assert.sameValue(re.lastIndex,3);assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_capture : accepted "var n;var m;var re=/ab/g;function set(k){re.lastIndex={valueOf:function(){n++;return n;}};n=0;}set(8);m=re.exec('aba');assert.sameValue(m,null);assert.sameValue(re.lastIndex,0);assert.sameValue(n,1);set(-2);m=re.exec('xab');assert.sameValue(m.length,1);assert.sameValue(m[0],'ab');assert.sameValue(re.lastIndex,3);assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_twice : accepted "var n=0;var re=/a/g;re.lastIndex={valueOf:function(){n++;n++;return 1;}};var m=re.exec('ba');assert.sameValue(m.length,1);assert.sameValue(m[0],'a');assert.sameValue(re.lastIndex,2);assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_suffix : accepted "var n=0;var start={valueOf:function(){n++;return 7;}};var re=/b/;re.lastIndex=start;var m=re.exec('ab');assert.notSameValue(m,null);assert.sameValue(m.length,1);assert.sameValue(m[0],'b');assert.sameValue(re.lastIndex,start);assert.sameValue(n,1);re.exec('b');" = false := by kernel_rfl

end JsProof.Test262.RegExpCount.Boundary

#print axioms JsProof.Test262.RegExpCount.Boundary.excluded_prefix
#print axioms JsProof.Test262.RegExpCount.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpCount.Boundary.excluded_update
#print axioms JsProof.Test262.RegExpCount.Boundary.excluded_helper
#print axioms JsProof.Test262.RegExpCount.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCount.Boundary.excluded_capture
#print axioms JsProof.Test262.RegExpCount.Boundary.excluded_twice
#print axioms JsProof.Test262.RegExpCount.Boundary.excluded_suffix
