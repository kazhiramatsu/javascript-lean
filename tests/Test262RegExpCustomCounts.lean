import Test262RegExpCustom
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCustom.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem counts_reuse : checked r#"var old;var after;var reads;var writes;var n;var ans;var f={get lastIndex(){reads++;return old;},set lastIndex(v){writes++;old=v;},exec(){n++;old=after;return null;}};function seed(a,b){old=a;after=b;reads=0;writes=0;n=0;}seed(0,0);ans=RegExp.prototype[Symbol.search].call(f,'s');assert.sameValue(ans,-1);assert.sameValue(old,0);assert.sameValue(reads,2);assert.sameValue(writes,0);assert.sameValue(n,1);seed(8,8);ans=RegExp.prototype[Symbol.search].call(f,'s');assert.sameValue(ans,-1);assert.sameValue(old,8);assert.sameValue(reads,2);assert.sameValue(writes,1);assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem counts_restore : checked r#"var old;var after;var reads;var writes;var n;var ans;var f={get lastIndex(){reads++;return old;},set lastIndex(v){writes++;old=v;},exec(){n++;old=after;return null;}};function seed(a,b){old=a;after=b;reads=0;writes=0;n=0;}seed(7,4);ans=RegExp.prototype[Symbol.search].call(f,'s');assert.sameValue(ans,-1);assert.sameValue(old,7);assert.sameValue(reads,2);assert.sameValue(writes,2);assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem counts_nan : checked r#"var old;var after;var reads;var writes;var n;var ans;var f={get lastIndex(){reads++;return old;},set lastIndex(v){writes++;old=v;},exec(){n++;old=after;return null;}};function seed(a,b){old=a;after=b;reads=0;writes=0;n=0;}seed(NaN,NaN);ans=RegExp.prototype[Symbol.search].call(f,'s');assert.sameValue(ans,-1);assert.sameValue(old,NaN);assert.sameValue(reads,2);assert.sameValue(writes,1);assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem counts_signed : checked r#"var old;var after;var reads;var writes;var n;var ans;var f={get lastIndex(){reads++;return old;},set lastIndex(v){writes++;old=v;},exec(){n++;old=after;return null;}};function seed(a,b){old=a;after=b;reads=0;writes=0;n=0;}seed(-0,0);ans=RegExp.prototype[Symbol.search].call(f,'s');assert.sameValue(ans,-1);assert.sameValue(old,-0);assert.sameValue(reads,2);assert.sameValue(writes,2);assert.sameValue(n,1);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCustom.Controls

#print axioms JsProof.Test262.RegExpCustom.Controls.counts_reuse
#print axioms JsProof.Test262.RegExpCustom.Controls.counts_restore
#print axioms JsProof.Test262.RegExpCustom.Controls.counts_nan
#print axioms JsProof.Test262.RegExpCustom.Controls.counts_signed
