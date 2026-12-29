import Test262StringPatternSearch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternSearch.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternSearch.lexAll s | none
  let c ← StringPatternSearch.parse ts
  return StringPatternSearch.check c

theorem wrong : checked r#"var topic = new String("abcd123");
if (topic.search("cd") !== 3) {
 throw new Test262Error("wrong start: " + topic.search("cd"));
}
"# = some false := by kernel_rfl
theorem wrongPair : checked r#"var topic = new String("blue");
if (topic.search(/l/) !== topic.search(/u/g)) {
 throw new Test262Error("wrong start: " + topic.search(/l/));
}
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternSearch.Wrong.wrong
#print axioms JsProof.Test262.StringPatternSearch.Wrong.wrongPair

end JsProof.Test262.StringPatternSearch.Wrong
