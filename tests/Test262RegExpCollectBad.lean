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

theorem bad_index : checked r#"var r=/(?:a|bc)\d?/g;var xs=[];var ys=["a","bc"];do{var m=r.exec("abc7");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some false := by kernel_rfl

theorem bad_missing : checked r#"var r=/b/g;var xs=[];var ys=[""];do{var m=r.exec("aaa");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some false := by kernel_rfl

theorem bad_before : checked r#"var r=/q/;var xs=[];var ys=[];do{var m=r.exec("q");if(m!==null){xs.push(m[0]);}else{break;}}while(xs.length<0);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some false := by kernel_rfl

theorem bad_order : checked r#"var r=/(?:a|bc)\d?/g;var xs=[];var ys=["bc7","a"];do{var m=r.exec("abc7");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCollect.Controls

#print axioms JsProof.Test262.RegExpCollect.Controls.bad_index
#print axioms JsProof.Test262.RegExpCollect.Controls.bad_missing
#print axioms JsProof.Test262.RegExpCollect.Controls.bad_before
#print axioms JsProof.Test262.RegExpCollect.Controls.bad_order
