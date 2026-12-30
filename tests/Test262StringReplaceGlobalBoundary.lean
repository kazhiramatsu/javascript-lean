import Test262StringReplaceGlobal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringReplaceGlobal.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringReplaceGlobal.lexAll s | return false
  return (StringReplaceGlobal.parse ts).isSome

theorem excluded_missing : admitted r#"var regex = new RegExp(missing,"g");
var text = String("ab");
var insert = "-";
if (text.replace(regex, insert) !== "-a-b-") { throw new Test262Error("bad result " + text.replace(regex, insert)); }

"# = false := by kernel_rfl
theorem excluded_wrong : admitted r#"var regex = new RegExp(missing,"g");
var text = String("ab");
var insert = "-";
if (text.replace(regex, insert) !== "-a-b-") { throw new Test262Error("bad result " + text.replace(regex, insert)); }
var item;
"# = false := by kernel_rfl
theorem excluded_same : admitted r#"var regex = new RegExp(regex,"g");
var text = String("ab");
var insert = "-";
if (text.replace(regex, insert) !== "-a-b-") { throw new Test262Error("bad result " + text.replace(regex, insert)); }
var regex;
"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var regex = new RegExp(missing,"gg");
var text = String("ab");
var insert = "-";
if (text.replace(regex, insert) !== "-a-b-") { throw new Test262Error("bad result " + text.replace(regex, insert)); }
var missing;
"# = false := by kernel_rfl
theorem excluded_nonglobal : admitted r#"var seed = {toString: function(){}};
if (String(seed).replace(/d/,void 0) !== "unundefinedefineundefined") { throw new Test262Error("bad result " + String(seed).replace(/d/,void 0)); }
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var String = {toString: function(){}};
if (String(String).replace(/d/g,void 0) !== "unundefinedefineundefined") { throw new Test262Error("bad result " + String(String).replace(/d/g,void 0)); }
"# = false := by kernel_rfl
theorem excluded_ignored : admitted r#"var seed = {toString: function(){}};
if (String(seed).replace(/d/g,void 0) !== "unundefinedefineundefined") { throw new Test262Error("bad result " + String(seed).replace(/d/g,void 0)); }
replay();
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringReplaceGlobal.Boundary.excluded_missing
#print axioms JsProof.Test262.StringReplaceGlobal.Boundary.excluded_wrong
#print axioms JsProof.Test262.StringReplaceGlobal.Boundary.excluded_same
#print axioms JsProof.Test262.StringReplaceGlobal.Boundary.excluded_extra
#print axioms JsProof.Test262.StringReplaceGlobal.Boundary.excluded_nonglobal
#print axioms JsProof.Test262.StringReplaceGlobal.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringReplaceGlobal.Boundary.excluded_ignored

end JsProof.Test262.StringReplaceGlobal.Boundary
