import Test262StringReplacePlain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplacePlain.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringReplacePlain.lexAll s | none
  let c ← StringReplacePlain.parse ts
  return StringReplacePlain.check c

theorem bad_offset : checked r#"if (function(){return "XYnullZ";}().replace(null,function(a,b,c){return b+"!";}) !== "XY3!Z") { throw new Test262Error("bad result " + function(){return "XYnullZ";}().replace(null,function(a,b,c){return b+"!";})); }
"# = some false := by kernel_rfl
theorem bad_entry : checked r#"var src={valueOf:function(){},toString:void 0};
if (new String(src).replace(function(){}(),combine) !== "0undefined") { throw new Test262Error("bad result " + new String(src).replace(function(){}(),combine)); }
function combine(m,i,s){return m+i+s;};
"# = some false := by kernel_rfl
theorem bad_value : checked r#"var holder=new Boolean;
holder.replace=String.prototype.replace;
if (holder.replace(function(){return false;}(),other) !== "false") { throw new Test262Error("bad result " + holder.replace(function(){return false;}(),other)); }
var other;
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringReplacePlain.Wrong.bad_offset
#print axioms JsProof.Test262.StringReplacePlain.Wrong.bad_entry
#print axioms JsProof.Test262.StringReplacePlain.Wrong.bad_value

end JsProof.Test262.StringReplacePlain.Wrong
