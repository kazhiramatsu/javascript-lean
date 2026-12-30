import Test262StringSplitLog
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitLog.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringSplitLog.lexAll s | return false
  return (StringSplitLog.parse ts).isSome

theorem excluded_restricted : admitted r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); return
0; }});
assert.sameValue(events.join("|"), "n|s");"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var events = [];
"xyx".split({toString(){ other.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); return 0; }});
assert.sameValue(events.join("|"), "n|s");"# = false := by kernel_rfl
theorem excluded_unresolved : admitted r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); return 0; }});
assert.sameValue(other.join("|"), "n|s");"# = false := by kernel_rfl
theorem excluded_inverted : admitted r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "x"; }},
  {toString(){ events.push("n"); return 0; }});
assert.sameValue(events.join("|"), "n|s");"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); return 0; }});
assert.sameValue(events.join("|"), "n|s");events.push(1);"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"var events = [];
"xyx".split({get toString(){ events.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); return 0; }});
assert.sameValue(events.join("|"), "n|s");"# = false := by kernel_rfl
theorem excluded_changed : admitted r#"var events = [];
"xyx".split({toString(){ events.shift("s"); return "x"; }},
  {valueOf(){ events.push("n"); return 0; }});
assert.sameValue(events.join("|"), "n|s");"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); events.push(1);return 0; }});
assert.sameValue(events.join("|"), "n|s");"# = false := by kernel_rfl
theorem excluded_unsafe : admitted r#"var events = [];
"xyx".split({toString(){ events.push("s"); return "x"; }},
  {valueOf(){ events.push("n"); return 9007199254740992; }});
assert.sameValue(events.join("|"), "n|s");"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitLog.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringSplitLog.Boundary.excluded_alias
#print axioms JsProof.Test262.StringSplitLog.Boundary.excluded_unresolved
#print axioms JsProof.Test262.StringSplitLog.Boundary.excluded_inverted
#print axioms JsProof.Test262.StringSplitLog.Boundary.excluded_extra
#print axioms JsProof.Test262.StringSplitLog.Boundary.excluded_getter
#print axioms JsProof.Test262.StringSplitLog.Boundary.excluded_changed
#print axioms JsProof.Test262.StringSplitLog.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringSplitLog.Boundary.excluded_unsafe

end JsProof.Test262.StringSplitLog.Boundary
