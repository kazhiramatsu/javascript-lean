import Test262StringReplaceGlobal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceGlobal.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringReplaceGlobal.lexAll s | none
  let c ← StringReplaceGlobal.parse ts
  return StringReplaceGlobal.check c

theorem gaps : checked r#"var regex = new RegExp(missing,"g");
var text = String("ab");
var insert = "-";
if (text.replace(regex, insert) !== "-a-b-") { throw new Test262Error("bad result " + text.replace(regex, insert)); }
var missing;
"# = some true := by kernel_rfl
theorem conversion : checked r#"var seed = {toString: function(){}};
if (String(seed).replace(/d/g,void 0) !== "unundefinedefineundefined") { throw new Test262Error("bad result " + String(seed).replace(/d/g,void 0)); }
"# = some true := by kernel_rfl
theorem terminal : checked r#"var regex = new RegExp(missing,"g");
var text = String("");
var insert = "!";
if (text.replace(regex, insert) !== "!") { throw new Test262Error("bad result " + text.replace(regex, insert)); }
var missing;
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceGlobal.Ordinary.gaps
#print axioms JsProof.Test262.StringReplaceGlobal.Ordinary.conversion
#print axioms JsProof.Test262.StringReplaceGlobal.Ordinary.terminal

end JsProof.Test262.StringReplaceGlobal.Ordinary
