import Test262RegExpCollect
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCollect.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_alias : accepted "var r=/(?:a|bc)\\d?/g;var xs=[];var ys=[\"a\",\"bc7\"];do{var r=r.exec(\"abc7\");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}" = false := by kernel_rfl

theorem excluded_method : accepted "var r=/(?:a|bc)\\d?/g;var xs=[];var ys=[\"a\",\"bc7\"];do{var m=r.test(\"abc7\");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}" = false := by kernel_rfl

theorem excluded_entry : accepted "var r=/(?:a|bc)\\d?/g;var xs=[];var ys=[\"a\",\"bc7\"];do{var m=r.exec(\"abc7\");if(m!==null){xs.push(m[1]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}" = false := by kernel_rfl

theorem excluded_receiver : accepted "var r=/(?:a|bc)\\d?/g;var xs=[];var ys=[\"a\",\"bc7\"];do{var m=r.exec(\"abc7\");if(m!==null){ys.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}" = false := by kernel_rfl

theorem excluded_left : accepted "var r=/(?:a|bc)\\d?/g;var xs=[];var ys=[\"a\",\"bc7\"];do{var m=r.exec(\"abc7\");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<xs.length;j++){assert.sameValue(ys[j],xs[j]);}" = false := by kernel_rfl

theorem excluded_newline : accepted "var r=/(?:a|bc)\\d?/g;var xs=[];var ys=[\"a\",\"bc7\"];do{var m=r.exec(\"abc7\");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j\n++){assert.sameValue(ys[j],xs[j]);}" = false := by kernel_rfl

theorem excluded_extra : accepted "var r=/(?:a|bc)\\d?/g;var xs=[];var ys=[\"a\",\"bc7\"];do{var m=r.exec(\"abc7\");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}xs=[];" = false := by kernel_rfl

theorem excluded_nullish : accepted "var r=/(?:a|bc)\\d?/g;var xs=[];var ys=[\"a\",\"bc7\"];do{var m=r.exec(\"abc7\");if(m!=null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}" = false := by kernel_rfl

theorem excluded_continue : accepted "var r=/(?:a|bc)\\d?/g;var xs=[];var ys=[\"a\",\"bc7\"];do{var m=r.exec(\"abc7\");if(m!==null){xs.push(m[0]);}else{continue;}}while(true);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}" = false := by kernel_rfl

theorem excluded_counter : accepted "var r=/a/;var xs=[];var ys=[\"a\",\"a\",\"a\"];do{var m=r.exec(\"aba\");if(m!==null){xs.push(m[0]);}else{break;}}while(ys.length<3);assert.sameValue(ys.length,xs.length);for(var j=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}" = false := by kernel_rfl

theorem excluded_loop_scope : accepted "var r=/(?:a|bc)\\d?/g;var xs=[];var ys=[\"a\",\"bc7\"];do{var m=r.exec(\"abc7\");if(m!==null){xs.push(m[0]);}else{break;}}while(true);assert.sameValue(ys.length,xs.length);for(var m=0;j<ys.length;j++){assert.sameValue(ys[j],xs[j]);}" = false := by kernel_rfl

end JsProof.Test262.RegExpCollect.Boundary

#print axioms JsProof.Test262.RegExpCollect.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpCollect.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpCollect.Boundary.excluded_entry
#print axioms JsProof.Test262.RegExpCollect.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpCollect.Boundary.excluded_left
#print axioms JsProof.Test262.RegExpCollect.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpCollect.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpCollect.Boundary.excluded_nullish
#print axioms JsProof.Test262.RegExpCollect.Boundary.excluded_continue
#print axioms JsProof.Test262.RegExpCollect.Boundary.excluded_counter
#print axioms JsProof.Test262.RegExpCollect.Boundary.excluded_loop_scope
