import Test262StringPatternOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPatternOrder.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringPatternOrder.lexAll s | return false
  return (StringPatternOrder.parse ts).isSome

theorem excluded_alias : admitted r#"var queryVal = {toString: function(){return "X";}};
var itemText = "aXb";
if (itemText.replace(queryVal, function() { return queryVal; }) !== "aundefinedb") {
  throw new Test262Error("mismatch " + itemText.replace(queryVal, function() { return queryVal; }));
}
var queryVal;
"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var queryVal = {toString: function(){return {};}, valueOf:function(){throw
"next";}};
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
"# = false := by kernel_rfl
theorem excluded_swap : admitted r#"var queryVal = {toString: function(){throw "first";}};
var replacementVal = {toString: function(){throw "last";}};
var itemText = 'a0';
try {
  var gotValue = itemText.replace(replacementVal, queryVal);
  throw new Test262Error("no exception");
} catch (cause) {
  if (cause !== "first") {
    throw new Test262Error("wrong exception " + cause);
  }
}
"# = false := by kernel_rfl
theorem excluded_wrongCatch : admitted r#"var queryVal = {toString: function(){throw "first";}};
var replacementVal = {toString: function(){throw "last";}};
var itemText = 'a0';
try {
  var gotValue = itemText.replace(queryVal, replacementVal);
  throw new Test262Error("no exception");
} catch (cause) {
  if (other !== "first") {
    throw new Test262Error("wrong exception " + cause);
  }
}
"# = false := by kernel_rfl
theorem excluded_absent : admitted r#"var queryVal = {toString: function(){return "X";}};
var itemText = "aXb";
if (itemText.replace(queryVal, function() { return delayedVal; }) !== "aundefinedb") {
  throw new Test262Error("mismatch " + itemText.replace(queryVal, function() { return delayedVal; }));
}

"# = false := by kernel_rfl
theorem excluded_dup : admitted r#"var queryVal = {toString: function(){}, toString: function(){throw "first";}};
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
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var queryVal = {toString: function(){return {};}, valueOf:function(){throw "next";}};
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
var other;"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringPatternOrder.Boundary.excluded_alias
#print axioms JsProof.Test262.StringPatternOrder.Boundary.excluded_line
#print axioms JsProof.Test262.StringPatternOrder.Boundary.excluded_swap
#print axioms JsProof.Test262.StringPatternOrder.Boundary.excluded_wrongCatch
#print axioms JsProof.Test262.StringPatternOrder.Boundary.excluded_absent
#print axioms JsProof.Test262.StringPatternOrder.Boundary.excluded_dup
#print axioms JsProof.Test262.StringPatternOrder.Boundary.excluded_trailing

end JsProof.Test262.StringPatternOrder.Boundary
