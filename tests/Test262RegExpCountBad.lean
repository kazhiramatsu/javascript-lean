import Test262RegExpCount
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCount.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_count : checked r#"var n=0;var start={valueOf:function(){n++;return 7;}};var re=/b/;re.lastIndex=start;var m=re.exec('ab');assert.notSameValue(m,null);assert.sameValue(m.length,1);assert.sameValue(m[0],'b');assert.sameValue(re.lastIndex,start);assert.sameValue(n,0);"# = some false := by kernel_rfl

theorem bad_identity : checked r#"var n=0;var start={valueOf:function(){n++;return 0;}};var re=/b/g;re.lastIndex=start;var m=re.exec('ab');assert.notSameValue(m,null);assert.sameValue(m.length,1);assert.sameValue(m[0],'b');assert.sameValue(re.lastIndex,start);assert.sameValue(n,1);"# = some false := by kernel_rfl

theorem bad_end : checked r#"var n=0;var re=/a/g;re.lastIndex={valueOf:function(){n++;return 1;}};var m=re.exec('ba');assert.sameValue(m.length,1);assert.sameValue(m[0],'a');assert.sameValue(re.lastIndex,0);assert.sameValue(n,1);"# = some false := by kernel_rfl

theorem bad_state : checked r#"var n;var m;var re=/ab/g;function set(k){re.lastIndex={valueOf:function(){n++;return k;}};n=0;}set(8);m=re.exec('aba');assert.sameValue(m,null);assert.sameValue(re.lastIndex,0);assert.sameValue(n,1);set(-2);m=re.exec('xab');assert.sameValue(m.length,1);assert.sameValue(m[0],'ab');assert.sameValue(re.lastIndex,0);assert.sameValue(n,1);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCount.Controls

#print axioms JsProof.Test262.RegExpCount.Controls.bad_count
#print axioms JsProof.Test262.RegExpCount.Controls.bad_identity
#print axioms JsProof.Test262.RegExpCount.Controls.bad_end
#print axioms JsProof.Test262.RegExpCount.Controls.bad_state
