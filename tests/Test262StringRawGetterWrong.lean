import Test262StringRawGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRawGetter.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringRawGetter.lexAll s | none
  let c ← StringRawGetter.parse ts
  return StringRawGetter.check c

theorem beyond : checked r#"var holder = {raw:{length:2}};
Object.defineProperty(holder.raw, '2', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
"# = some false := by kernel_rfl
theorem class_check : checked r#"var holder = {raw:{}};
Object.defineProperty(holder.raw, 'length', {get: function(){throw new Test262Error();}});
assert.throws(TypeError,function(){String.raw(holder);});
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringRawGetter.Wrong.beyond
#print axioms JsProof.Test262.StringRawGetter.Wrong.class_check

end JsProof.Test262.StringRawGetter.Wrong
