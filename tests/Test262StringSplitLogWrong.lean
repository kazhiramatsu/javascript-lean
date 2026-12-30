import Test262StringSplitLog
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitLog.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSplitLog.lexAll s | none
  let c ← StringSplitLog.parse ts
  return StringSplitLog.check c

theorem reversed : checked r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); return 4; }});
assert.sameValue(events.join("|"), "s|n");"# = some false := by kernel_rfl
theorem omitted : checked r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); return 0; }});
assert.sameValue(events.join("|"), "n");"# = some false := by kernel_rfl
theorem empty_log : checked r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); return 0; }});
assert.sameValue(events.join("|"), "");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitLog.Wrong.reversed
#print axioms JsProof.Test262.StringSplitLog.Wrong.omitted
#print axioms JsProof.Test262.StringSplitLog.Wrong.empty_log

end JsProof.Test262.StringSplitLog.Wrong
