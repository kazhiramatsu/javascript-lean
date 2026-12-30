import Test262StringRawGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRawGetter.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringRawGetter.lexAll s | return false
  return (StringRawGetter.parse ts).isSome

theorem excluded_other_base : admitted r#"var holder = {raw:{length:4}};
Object.defineProperty(holder.raw, '0', {get: function(){throw new Test262Error();},configurable:true});
assert.throws(Test262Error,function(){String.raw(holder);});
delete other.raw['0']; holder.raw['0']='ok';
Object.defineProperty(holder.raw, '2', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
"# = false := by kernel_rfl
theorem excluded_mismatched : admitted r#"var holder = {raw:{length:4}};
Object.defineProperty(holder.raw, '0', {get: function(){throw new Test262Error();},configurable:true});
assert.throws(Test262Error,function(){String.raw(holder);});
delete holder.raw['0']; holder.raw['1']='ok';
Object.defineProperty(holder.raw, '2', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
"# = false := by kernel_rfl
theorem excluded_locked : admitted r#"var holder = {raw:{length:4}};
Object.defineProperty(holder.raw, '0', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
delete holder.raw['0']; holder.raw['0']='ok';
Object.defineProperty(holder.raw, '2', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
"# = false := by kernel_rfl
theorem excluded_spread : admitted r#"var holder = {raw:{length:4}};
Object.defineProperty(holder.raw, '0', {get: function(){throw new Test262Error();},configurable:true});
assert.throws(Test262Error,function(){String.raw(...[holder]);});
delete holder.raw['0']; holder.raw['0']='ok';
Object.defineProperty(holder.raw, '2', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
"# = false := by kernel_rfl
theorem excluded_nonstandard : admitted r#"var holder = {raw:{length:4.5}};
Object.defineProperty(holder.raw, '0', {get: function(){throw new Test262Error();},configurable:true});
assert.throws(Test262Error,function(){String.raw(holder);});
delete holder.raw['0']; holder.raw['0']='ok';
Object.defineProperty(holder.raw, '2', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
"# = false := by kernel_rfl
theorem excluded_empty : admitted r#"var holder = {};
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var holder = {raw:{length:4}};
Object.defineProperty(holder.raw, '0', {get: function(){throw new Test262Error();},configurable:true});
assert.throws(Test262Error,function(){String.raw(holder);});
delete holder.raw['0']; holder.raw['0']='ok';
Object.defineProperty(holder.raw, '2', {get: function(){throw new Test262Error();}});
assert.throws(Test262Error,function(){String.raw(holder);});
x();
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringRawGetter.Boundary.excluded_other_base
#print axioms JsProof.Test262.StringRawGetter.Boundary.excluded_mismatched
#print axioms JsProof.Test262.StringRawGetter.Boundary.excluded_locked
#print axioms JsProof.Test262.StringRawGetter.Boundary.excluded_spread
#print axioms JsProof.Test262.StringRawGetter.Boundary.excluded_nonstandard
#print axioms JsProof.Test262.StringRawGetter.Boundary.excluded_empty
#print axioms JsProof.Test262.StringRawGetter.Boundary.excluded_trailing

end JsProof.Test262.StringRawGetter.Boundary
