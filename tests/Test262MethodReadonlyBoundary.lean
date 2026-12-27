import Test262MethodReadonly
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.MethodReadonly.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem replaced : accepted "if (!(String.prototype.slice.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.slice.hasOwnProperty('length')); }var old=String.prototype.slice.length; verifyNotWritable(String.prototype.substring, 'length', null, function(){return 'fresh';});if (String.prototype.slice.length !== old) { throw new Test262Error('unexpected' + String.prototype.slice.length); }" = false := by kernel_rfl

theorem shadow : accepted "if (!(String.prototype.slice.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.slice.hasOwnProperty('length')); }var verifyNotWritable=String.prototype.slice.length; verifyNotWritable(String.prototype.slice, 'length', null, function(){return 'fresh';});if (String.prototype.slice.length !== verifyNotWritable) { throw new Test262Error('unexpected' + String.prototype.slice.length); }" = false := by kernel_rfl

theorem other_test : accepted "if (!(String.prototype.slice.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.slice.hasOwnProperty('length')); }var old=String.prototype.slice.length; verifyNotWritable(String.prototype.slice, 'length', null, function(){return 'fresh';});if (String.prototype.slice.length !== stale) { throw new Test262Error('unexpected' + String.prototype.slice.length); }" = false := by kernel_rfl

theorem other_value : accepted "if (!(String.prototype.length.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + String.prototype.length.hasOwnProperty('length')); }var old=String.prototype.length.length; verifyNotWritable(String.prototype.length, 'length', 'name', function(){return 'fresh';});if (String.prototype.length.length !== old) { throw new Test262Error('unexpected' + String.prototype.length.length); }" = false := by kernel_rfl

theorem body : accepted "if (!(Math.abs.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + Math.abs.hasOwnProperty('length')); }var old=Math.abs.length; verifyNotWritable(Math.abs, 'length', null, function(){return dynamic();});if (Math.abs.length !== old) { throw new Test262Error('unexpected' + Math.abs.length); }" = false := by kernel_rfl

theorem missing_write : accepted "if (!(Math.abs.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + Math.abs.hasOwnProperty('length')); }if (Math.abs.length !== 1) { throw new Test262Error('unexpected' + Math.abs.length); }" = false := by kernel_rfl

theorem extra_call : accepted "if (!(Math.abs.hasOwnProperty('length'))) { throw new Test262Error('unexpected' + Math.abs.hasOwnProperty('length')); }var old=Math.abs.length; verifyNotWritable(Math.abs, 'length', null, function(){return 'fresh';});if (Math.abs.length !== old) { throw new Test262Error('unexpected' + Math.abs.length); }other();" = false := by kernel_rfl

end JsProof.Test262.MethodReadonly.Boundary

#print axioms JsProof.Test262.MethodReadonly.Boundary.replaced
#print axioms JsProof.Test262.MethodReadonly.Boundary.shadow
#print axioms JsProof.Test262.MethodReadonly.Boundary.other_test
#print axioms JsProof.Test262.MethodReadonly.Boundary.other_value
#print axioms JsProof.Test262.MethodReadonly.Boundary.body
#print axioms JsProof.Test262.MethodReadonly.Boundary.missing_write
#print axioms JsProof.Test262.MethodReadonly.Boundary.extra_call
