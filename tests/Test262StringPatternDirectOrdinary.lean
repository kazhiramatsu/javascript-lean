import Test262StringPatternDirect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternDirect.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternDirect.lexAll s | none
  let c ← StringPatternDirect.parse ts
  return StringPatternDirect.check c

theorem returns : checked r#"if (function(){return "xnullx";}().match(null)[0] !== "null") {throw new Test262Error("bad" + function(){return "xnullx";}().match(null)[0]);}
"# = some true := by kernel_rfl
theorem abstract_num : checked r#"if ("aba".search() !== 0) {throw new Test262Error("bad");}
if ("cab".search("ab") != 1) {throw new Test262Error("bad" + ("cab".search("ab")));}
"# = some true := by kernel_rfl
theorem assigned : checked r#"var locationIndex = "xcat".search("cat");
"# = some true := by kernel_rfl
theorem coerced : checked r#"var seed = {valueOf:function(){},toString:void 0};
if (new String(seed).search(function(){}()) !== 0) {throw new Test262Error("bad");}
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPatternDirect.Ordinary.returns
#print axioms JsProof.Test262.StringPatternDirect.Ordinary.abstract_num
#print axioms JsProof.Test262.StringPatternDirect.Ordinary.assigned
#print axioms JsProof.Test262.StringPatternDirect.Ordinary.coerced

end JsProof.Test262.StringPatternDirect.Ordinary
