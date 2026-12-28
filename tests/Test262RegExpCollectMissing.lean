import Test262RegExpCollect
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCollect.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem missing_first : checked r#"var r=/b/g;var xs=[];var ys=[];do{var m=r.exec("aaa");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some true := by kernel_rfl

theorem missing_second : checked r#"var r=/a+/g;var xs=[];var ys=["aa"];do{var m=r.exec("baac");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some true := by kernel_rfl

theorem missing_sticky : checked r#"var r=/a/y;var xs=[];var ys=["a","a"];do{var m=r.exec("aabaaa");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some true := by kernel_rfl

theorem missing_groups : checked r#"var r=/(?:a|bc)\d?/g;var xs=[];var ys=["a","bc7"];do{var m=r.exec("abc7");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCollect.Controls

#print axioms JsProof.Test262.RegExpCollect.Controls.missing_first
#print axioms JsProof.Test262.RegExpCollect.Controls.missing_second
#print axioms JsProof.Test262.RegExpCollect.Controls.missing_sticky
#print axioms JsProof.Test262.RegExpCollect.Controls.missing_groups
