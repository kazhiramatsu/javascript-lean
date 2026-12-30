import Test262StringReplacePlain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplacePlain.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringReplacePlain.lexAll s | none
  let c ← StringReplacePlain.parse ts
  return StringReplacePlain.check c

theorem offset : checked r#"if (function(){return "XYnullZ";}().replace(null,function(a,b,c){return b+"!";}) !== "XY2!Z") { throw new Test262Error("bad result " + function(){return "XYnullZ";}().replace(null,function(a,b,c){return b+"!";})); }
"# = some true := by kernel_rfl
theorem template : checked r#"if (String(void 0).replace("d",undefined) !== "unundefinedefined") { throw new Test262Error("bad result " + String(void 0).replace("d",undefined)); }
"# = some true := by kernel_rfl
theorem captured : checked r#"var src={valueOf:function(){},toString:void 0};
if (new String(src).replace(function(){}(),combine) !== "undefined0undefined") { throw new Test262Error("bad result " + new String(src).replace(function(){}(),combine)); }
function combine(m,i,s){return m+i+s;};
"# = some true := by kernel_rfl
theorem borrow : checked r#"var holder=new Boolean;
holder.replace=String.prototype.replace;
if (holder.replace(function(){return false;}(),other) !== "undefined") { throw new Test262Error("bad result " + holder.replace(function(){return false;}(),other)); }
var other;
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringReplacePlain.Ordinary.offset
#print axioms JsProof.Test262.StringReplacePlain.Ordinary.template
#print axioms JsProof.Test262.StringReplacePlain.Ordinary.captured
#print axioms JsProof.Test262.StringReplacePlain.Ordinary.borrow

end JsProof.Test262.StringReplacePlain.Ordinary
