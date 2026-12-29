import Test262StringCodeGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeGetter.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodeGetter.lexAll s | none
  let c ← StringCodeGetter.parse ts
  return StringCodeGetter.check c

theorem wrong_blame : checked r#"var trap = {};
Object.defineProperty(trap, "valueOf", {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.fromCharCode(42);});
"# = some false := by kernel_rfl
theorem wrong_class : checked r#"var trap = {};
Object.defineProperty(trap, "valueOf", {get: function(){throw new Test262Error();}});
assert.throws(RangeError,function(){String.fromCodePoint({valueOf:function(){throw new Test262Error();}});});
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringCodeGetter.Wrong.wrong_blame
#print axioms JsProof.Test262.StringCodeGetter.Wrong.wrong_class

end JsProof.Test262.StringCodeGetter.Wrong
