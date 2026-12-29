import Test262StringPatternSearch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternSearch.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternSearch.lexAll s | none
  let c ← StringPatternSearch.parse ts
  return StringPatternSearch.check c

theorem boxed : checked r#"var topic = new String("abcd123");
if (topic.search("cd") !== 2) {
 throw new Test262Error("wrong start: " + topic.search("cd"));
}
"# = some true := by kernel_rfl
theorem insensitive : checked r#"var topic = new String("abcd123");
if (topic.search(/BC/i) !== 1) {
 throw new Test262Error("wrong start: " + topic.search(/BC/i));
}
"# = some true := by kernel_rfl
theorem retained : checked r#"var topic = new String("abcd123");
var probe = /123/g;
if (topic.search(probe) !== 4) {
 throw new Test262Error("wrong start: " + topic.search(probe));
}
"# = some true := by kernel_rfl
theorem empty : checked r#"if (String("value").search(undefined) !== 0) {
 throw new Test262Error("wrong start: " + String("value").search(undefined));
}
"# = some true := by kernel_rfl
theorem absent : checked r#"var topic = new String("abcd123");
if (topic.search("ef") !== -1) {
 throw new Test262Error("wrong start: " + topic.search("ef"));
}
"# = some true := by kernel_rfl
theorem hoisted : checked r#"if (new String("yes").search(deferred) !== 0) {
 throw new Test262Error("wrong start: " + new String("yes").search(deferred));
}
var deferred;
"# = some true := by kernel_rfl
theorem pair : checked r#"var topic = new String("abcd123");
if (topic.search(/d/) !== topic.search(/d/g)) {
 throw new Test262Error("wrong start: " + topic.search(/d/));
}
"# = some true := by kernel_rfl
theorem repeatSaved : checked r#"var topic = new String("abcd123");
var probe = /123/g;
if (topic.search(probe) !== 4) {
 throw new Test262Error("wrong start: " + topic.search(probe));
}
if (topic.search(probe) !== 4) {
 throw new Test262Error("wrong start: " + topic.search(probe));
}
"# = some true := by kernel_rfl
theorem space : checked r#"var topic = "e \u0061bc";
if (topic.search(" a") !== 1) {
 throw new Test262Error("wrong start: " + topic.search(" a"));
}
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPatternSearch.Ordinary.boxed
#print axioms JsProof.Test262.StringPatternSearch.Ordinary.insensitive
#print axioms JsProof.Test262.StringPatternSearch.Ordinary.retained
#print axioms JsProof.Test262.StringPatternSearch.Ordinary.empty
#print axioms JsProof.Test262.StringPatternSearch.Ordinary.absent
#print axioms JsProof.Test262.StringPatternSearch.Ordinary.hoisted
#print axioms JsProof.Test262.StringPatternSearch.Ordinary.pair
#print axioms JsProof.Test262.StringPatternSearch.Ordinary.repeatSaved
#print axioms JsProof.Test262.StringPatternSearch.Ordinary.space

end JsProof.Test262.StringPatternSearch.Ordinary
