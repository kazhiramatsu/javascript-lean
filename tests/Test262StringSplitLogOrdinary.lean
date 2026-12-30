import Test262StringSplitLog
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitLog.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSplitLog.lexAll s | none
  let c ← StringSplitLog.parse ts
  return StringSplitLog.check c

theorem zero_limit : checked r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); return 0; }});
assert.sameValue(events.join("|"), "n|s");"# = some true := by kernel_rfl
theorem positive : checked r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); return 2; }});
assert.sameValue(events.join(":"), "n:s");"# = some true := by kernel_rfl
theorem wrap : checked r#"var events = [];
"xyx".split({toString(){ events.push("s"); return ""; }},
  {valueOf(){ events.push("n"); return 4294967296; }});
assert.sameValue(events.join(""), "ns");"# = some true := by kernel_rfl
theorem escaped : checked r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "-"; }},
  {valueOf(){ events.push("n"); return 1; }});
assert.sameValue(events.join("\u2192"), "n\u2192s");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringSplitLog.Ordinary.zero_limit
#print axioms JsProof.Test262.StringSplitLog.Ordinary.positive
#print axioms JsProof.Test262.StringSplitLog.Ordinary.wrap
#print axioms JsProof.Test262.StringSplitLog.Ordinary.escaped

end JsProof.Test262.StringSplitLog.Ordinary
