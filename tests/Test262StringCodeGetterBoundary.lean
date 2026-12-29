import Test262StringCodeGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeGetter.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringCodeGetter.lexAll s | return false
  return (StringCodeGetter.parse ts).isSome

theorem excluded_shadow : admitted r#"var Object = {};
Object.defineProperty(Object, "valueOf", {get: function(){throw new Test262Error();}});
assert.sameValue(String.fromCodePoint(66),"B");
"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"var trap = {};
Object.defineProperty(other, "valueOf", {get: function(){throw new Test262Error();}});
assert.sameValue(String.fromCodePoint(66),"B");
"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var trap = {};
Object.defineProperty(trap, "valueOf", {get: function(){throw new Test262Error();}});
"# = false := by kernel_rfl
theorem excluded_target_argument : admitted r#"var trap = {};
Object.defineProperty(trap, "valueOf", {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.fromCharCode(trap);});
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringCodeGetter.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringCodeGetter.Boundary.excluded_unrelated
#print axioms JsProof.Test262.StringCodeGetter.Boundary.excluded_missing
#print axioms JsProof.Test262.StringCodeGetter.Boundary.excluded_target_argument

end JsProof.Test262.StringCodeGetter.Boundary
