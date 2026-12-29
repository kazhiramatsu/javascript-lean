import Test262StringPatternSearch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternSearch.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringPatternSearch.lexAll s | return false
  return (StringPatternSearch.parse ts).isSome

theorem excluded_different : admitted r#"var topic = new String("abcd123");
if (stray.search("cd") !== 2) {
 throw new Test262Error("wrong start: " + topic.search("cd"));
}
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var String = new String("abcd123");
if (String.search("cd") !== 2) {
 throw new Test262Error("wrong start: " + String.search("cd"));
}
"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var topic = new String("abcd123");
var topic = /123/g;
if (topic.search(topic) !== 4) {
 throw new Test262Error("wrong start: " + topic.search(topic));
}
"# = false := by kernel_rfl
theorem excluded_split : admitted r#"var topic = new String("abcd123");
if (topic.search("cd") ! == 2) {
 throw new Test262Error("wrong start: " + topic.search("cd"));
}
"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var topic = new String("abcd123");
if (topic.search("cd") !== 2) {
 throw
new Test262Error("wrong start: " + topic.search("cd"));
}
"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"var topic = new String("abcd123");
if (topic.search(x) !== 2) {
 throw new Test262Error("wrong start: " + topic.search("cd"));
}
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var topic = new String("abcd123");
if (topic.search("cd") !== 2) {
 throw new Test262Error("wrong start: " + topic.search("cd"));
}
other();
"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"var topic = new String("abcd123");
if (topic.search(/cd/gg) !== 2) {
 throw new Test262Error("wrong start: " + topic.search("cd"));
}
"# = false := by kernel_rfl
theorem excluded_mutate : admitted r#"var topic = new String("abcd123");
if (topic.search("cd") !== 2) {
 f(); throw new Test262Error("wrong start: " + topic.search("cd"));
}
"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var topic = new String("abcd123");
if (topic.match("cd") !== 2) {
 throw new Test262Error("wrong start: " + topic.search("cd"));
}
"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"var topic = new String("abcd123");
if (topic.search.foo("cd") !== 2) {
 throw new Test262Error("wrong start: " + topic.search("cd"));
}
"# = false := by kernel_rfl
theorem excluded_constLater : admitted r#"if (new String("yes").search(deferred) !== 0) {
 throw new Test262Error("wrong start: " + new String("yes").search(deferred));
}
let deferred;
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_different
#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_split
#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_line
#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_unknown
#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_flag
#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_mutate
#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_missing
#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_suffix
#print axioms JsProof.Test262.StringPatternSearch.Boundary.excluded_constLater

end JsProof.Test262.StringPatternSearch.Boundary
