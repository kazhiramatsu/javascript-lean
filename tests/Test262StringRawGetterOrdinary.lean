import Test262StringRawGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRawGetter.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringRawGetter.lexAll s | none
  let c ← StringRawGetter.parse ts
  return StringRawGetter.check c

theorem after_delete : checked r#"var holder = {raw:{length:4}};
Object.defineProperty(holder.raw, '0', {get: function(){throw new Test262Error();},configurable:true});
assert.throws(Test262Error,function(){String.raw(holder);});
delete holder.raw['0']; holder.raw['0']='ok';
Object.defineProperty(holder.raw, '2', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
"# = some true := by kernel_rfl
theorem earliest : checked r#"var holder = {raw:{length:257}};
Object.defineProperty(holder.raw, '0', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
"# = some true := by kernel_rfl
theorem length : checked r#"var holder = {raw:{length:1}};
Object.defineProperty(holder.raw, 'length', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
"# = some true := by kernel_rfl
theorem absent_length : checked r#"var holder = {raw:{}};
Object.defineProperty(holder.raw, 'length', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
"# = some true := by kernel_rfl
theorem top : checked r#"var holder = {};
Object.defineProperty(holder, 'raw', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringRawGetter.Ordinary.after_delete
#print axioms JsProof.Test262.StringRawGetter.Ordinary.earliest
#print axioms JsProof.Test262.StringRawGetter.Ordinary.length
#print axioms JsProof.Test262.StringRawGetter.Ordinary.absent_length
#print axioms JsProof.Test262.StringRawGetter.Ordinary.top

end JsProof.Test262.StringRawGetter.Ordinary
