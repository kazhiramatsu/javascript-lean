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

theorem limit_zero : checked r#"var r=/q/;var xs=[];var ys=["q"];do{var m=r.exec("q");if(m!==null){xs.push(m[0]);}else{break;}}while(xs.length<0);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some true := by kernel_rfl

theorem limit_same : checked r#"var r=/a/;var xs=[];var ys=["a","a","a"];do{var m=r.exec("aba");if(m!==null){xs.push(m[0]);}else{break;}}while(xs.length<3);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some true := by kernel_rfl

theorem limit_empty : checked r#"var r=/(?:)/g;var xs=[];var ys=["",""];do{var m=r.exec("a");if(m!==null){xs.push(m[0]);}else{break;}}while(xs.length<2);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some true := by kernel_rfl

theorem limit_short : checked r#"var r=/a/g;var xs=[];var ys=["a"];do{var m=r.exec("ab");if(m!==null){xs.push(m[0]);}else{break;}}while(xs.length<3);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCollect.Controls

#print axioms JsProof.Test262.RegExpCollect.Controls.limit_zero
#print axioms JsProof.Test262.RegExpCollect.Controls.limit_same
#print axioms JsProof.Test262.RegExpCollect.Controls.limit_empty
#print axioms JsProof.Test262.RegExpCollect.Controls.limit_short
