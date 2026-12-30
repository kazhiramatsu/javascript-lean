import Test262StringReplacePlain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplacePlain.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringReplacePlain.lexAll s | return false
  return (StringReplacePlain.parse ts).isSome

theorem excluded_shadow : admitted r#"var src={valueOf:function(){},toString:void 0};
if (new String(src).replace(function(){}(),String) !== "undefined0undefined") { throw new Test262Error("bad result " + new String(src).replace(function(){}(),String)); }
function String(m,i,s){return m+i+s;};
"# = false := by kernel_rfl
theorem excluded_free : admitted r#"var src={valueOf:function(){},toString:void 0};
if (new String(src).replace(function(){}(),combine) !== "undefined0undefined") { throw new Test262Error("bad result " + new String(src).replace(function(){}(),combine)); }
"# = false := by kernel_rfl
theorem excluded_reorder : admitted r#"var src={valueOf:function(){},toString:void 0};
if (new String(src).replace(function(){}(),combine) !== "undefined0undefined") { throw new Test262Error("bad result " + new String(src).replace(function(){}(),combine)); }
function combine(m,i,s){return m+s+i;};
"# = false := by kernel_rfl
theorem excluded_wrong_formal : admitted r#"if (function(){return "XYnullZ";}().replace(null,function(a,b,c){return a+"!";}) !== "XY2!Z") { throw new Test262Error("bad result " + function(){return "XYnullZ";}().replace(null,function(a,b,c){return b+"!";})); }
"# = false := by kernel_rfl
theorem excluded_early : admitted r#"var holder=new Boolean;
holder.replace=String.prototype.replace;
if (holder.replace(function(){return
false;}(),other) !== "undefined") { throw new Test262Error("bad result " + holder.replace(function(){return false;}(),other)); }
var other;
"# = false := by kernel_rfl
theorem excluded_stray : admitted r#"if (String(void 0).replace("d",undefined) !== "unundefinedefined") { throw new Test262Error("bad result " + String(void 0).replace("d",undefined)); }
effect();
"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"if (String(void 0).replace("d",Function()) !== "unundefinedefined") { throw new Test262Error("bad result " + String(void 0).replace("d",undefined)); }
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringReplacePlain.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringReplacePlain.Boundary.excluded_free
#print axioms JsProof.Test262.StringReplacePlain.Boundary.excluded_reorder
#print axioms JsProof.Test262.StringReplacePlain.Boundary.excluded_wrong_formal
#print axioms JsProof.Test262.StringReplacePlain.Boundary.excluded_early
#print axioms JsProof.Test262.StringReplacePlain.Boundary.excluded_stray
#print axioms JsProof.Test262.StringReplacePlain.Boundary.excluded_dynamic

end JsProof.Test262.StringReplacePlain.Boundary
