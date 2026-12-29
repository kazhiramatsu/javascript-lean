import Test262StringPatternOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternOrder.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternOrder.lexAll s | none
  let c ← StringPatternOrder.parse ts
  return StringPatternOrder.check c

theorem wrongFirst : checked r#"var queryVal = {toString: function(){throw "first";}};
var replacementVal = {toString: function(){throw "last";}};
var itemText = 'a0';
try {
  var gotValue = itemText.replace(queryVal, replacementVal);
  throw new Test262Error("no exception");
} catch (cause) {
  if (cause !== "last") {
    throw new Test262Error("wrong exception " + cause);
  }
}
"# = some false := by kernel_rfl
theorem wrongNext : checked r#"var queryVal = {toString: function(){return {};}, valueOf:function(){throw "next";}};
var replacementVal = {toString: function(){throw "last";}};
var itemText = new String("x2");
try {
  var gotValue = itemText.replace(queryVal, replacementVal);
  throw new Test262Error("no exception");
} catch (cause) {
  if (cause !== "last") {
    throw new Test262Error("wrong exception " + cause);
  }
}
"# = some false := by kernel_rfl
theorem wrongNormal : checked r#"var queryVal = {toString: function(){return "X";}};
var itemText = "aXb";
if (itemText.replace(queryVal, function() { return delayedVal; }) !== "ab") {
  throw new Test262Error("mismatch " + itemText.replace(queryVal, function() { return delayedVal; }));
}
var delayedVal;
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternOrder.Wrong.wrongFirst
#print axioms JsProof.Test262.StringPatternOrder.Wrong.wrongNext
#print axioms JsProof.Test262.StringPatternOrder.Wrong.wrongNormal

end JsProof.Test262.StringPatternOrder.Wrong
