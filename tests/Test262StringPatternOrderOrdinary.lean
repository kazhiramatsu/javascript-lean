import Test262StringPatternOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternOrder.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringPatternOrder.lexAll s | none
  let c ← StringPatternOrder.parse ts
  return StringPatternOrder.check c

theorem firstFailure : checked r#"var queryVal = {toString: function(){throw "first";}};
var replacementVal = {toString: function(){throw "last";}};
var itemText = 'a0';
try {
  var gotValue = itemText.replace(queryVal, replacementVal);
  throw new Test262Error("no exception");
} catch (cause) {
  if (cause !== "first") {
    throw new Test262Error("wrong exception " + cause);
  }
}
"# = some true := by kernel_rfl
theorem nextFailure : checked r#"var queryVal = {toString: function(){return {};}, valueOf:function(){throw "next";}};
var replacementVal = {toString: function(){throw "last";}};
var itemText = new String("x2");
try {
  var gotValue = itemText.replace(queryVal, replacementVal);
  throw new Test262Error("no exception");
} catch (cause) {
  if (cause !== "next") {
    throw new Test262Error("wrong exception " + cause);
  }
}
"# = some true := by kernel_rfl
theorem replaceFailure : checked r#"var queryVal = {toString: function(){return {};}, valueOf:function(){return 9;}};
var replacementVal = {toString: function(){throw "last";}};
try {
  var gotValue = "c5".replace(queryVal, replacementVal);
  throw new Test262Error("no exception");
} catch (cause) {
  if (cause !== "last") {
    throw new Test262Error("wrong exception " + cause);
  }
}
"# = some true := by kernel_rfl
theorem noMatch : checked r#"var queryVal = {toString: function(){return "no";}};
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
"# = some true := by kernel_rfl
theorem closureClaim : checked r#"var queryVal = {toString: function(){return "X";}};
var itemText = "aXb";
if (itemText.replace(queryVal, function() { return delayedVal; }) !== "aundefinedb") {
  throw new Test262Error("mismatch " + itemText.replace(queryVal, function() { return delayedVal; }));
}
var delayedVal;
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringPatternOrder.Ordinary.firstFailure
#print axioms JsProof.Test262.StringPatternOrder.Ordinary.nextFailure
#print axioms JsProof.Test262.StringPatternOrder.Ordinary.replaceFailure
#print axioms JsProof.Test262.StringPatternOrder.Ordinary.noMatch
#print axioms JsProof.Test262.StringPatternOrder.Ordinary.closureClaim

end JsProof.Test262.StringPatternOrder.Ordinary
