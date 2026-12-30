import Test262StringCodeGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeGetter.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodeGetter.lexAll s | none
  let c ← StringCodeGetter.parse ts
  return StringCodeGetter.check c

theorem other_target : checked r#"var trap = {};
Object.defineProperty(trap, "valueOf", {get: function(){throw new Test262Error();}});
assert.sameValue(String.fromCodePoint(70),"F");
"# = some true := by kernel_rfl
theorem argument_throw : checked r#"var trap = {};
Object.defineProperty(trap, "valueOf", {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.fromCodePoint(23,{toString:function(){throw new Test262Error();}});});
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringCodeGetter.Ordinary.other_target
#print axioms JsProof.Test262.StringCodeGetter.Ordinary.argument_throw

end JsProof.Test262.StringCodeGetter.Ordinary
