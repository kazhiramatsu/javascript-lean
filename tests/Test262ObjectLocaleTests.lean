import Test262ObjectLocaleReceivers
import Test262Reflexivity

/-!
Individual source controls for mode sensitivity, non-callability,
write probes and a line break hidden in a block comment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLocale
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2000000

#print axioms JsProof.Objects.Invocation.getV
#print axioms JsProof.Objects.Invocation.invoke
#print axioms JsProof.Objects.Invocation.getV_iff
#print axioms JsProof.Objects.Invocation.apply_iff
#print axioms JsProof.Objects.Invocation.invoke_iff
#print axioms JsProof.Objects.Invocation.Invoked.unique
#print axioms JsProof.Objects.Invocation.nullish
#print axioms JsProof.Objects.Invocation.non_callable
#print axioms JsProof.Objects.Invocation.success
#print axioms JsProof.Test262.ObjectLocale.lexAll
#print axioms JsProof.Test262.ObjectLocale.parse
#print axioms JsProof.Test262.ObjectLocale.methodCall
#print axioms JsProof.Test262.ObjectLocale.Program.check
#print axioms JsProof.Test262.ObjectLocale.method_iff
#print axioms JsProof.Test262.ObjectLocale.inner_receiver
#print axioms JsProof.Test262.ObjectLocale.explicit_nullish
#print axioms JsProof.Test262.ObjectLocale.strict_binding
#print axioms JsProof.Test262.ObjectLocale.sloppy_boolean
#print axioms JsProof.Test262.ObjectLocale.all_at
#print axioms JsProof.Test262.ObjectLocale.no_keys
#print axioms JsProof.Test262.ObjectLocale.write_probe
#print axioms JsProof.Test262.ObjectLocale.eval_iff
#print axioms JsProof.Test262.ObjectLocale.phase_iff
#print axioms JsProof.Test262.ObjectLocale.step_iff
#print axioms JsProof.Test262.ObjectLocale.Step.loop_empty
#print axioms JsProof.Test262.ObjectLocale.Step.unwritable
#print axioms JsProof.Test262.ObjectLocale.process_iff
#print axioms JsProof.Test262.ObjectLocale.prepare_iff
#print axioms JsProof.Test262.ObjectLocale.execute_iff
#print axioms JsProof.Test262.ObjectLocale.run_iff
#print axioms JsProof.Test262.ObjectLocale.Ran.unique
#print axioms JsProof.Test262.ObjectLocale.Ran.focus
#print axioms JsProof.Test262.ObjectLocale.check_iff
#print axioms JsProof.Test262.ObjectLocale.pass
#print axioms JsProof.Test262.ObjectLocale.passBoth
#print axioms JsProof.Test262.ObjectLocale.Pass.calls
#print axioms JsProof.Test262.ObjectLocale.method_receives
#print axioms JsProof.Test262.ObjectLocale.getter_receives
#print axioms JsProof.Test262.ObjectLocale.distinct
#print axioms JsProof.Test262.ObjectLocale.reserved_arguments

namespace Tests

def accepts (helper strict : Bool) (src : String) : Bool :=
  match lexAll src with
  | .error _ => false
  | .ok ts => (parse ts).any (Program.check helper strict)

example : accepts false true "Object.defineProperty(Boolean.prototype,'toString',{get:function(){var s=typeof this;return function(){return s}}});assert.sameValue(false.toLocaleString(),'boolean');" = true := by kernel_rfl
example : accepts false false "Boolean.prototype.toString=function(){return typeof this;};assert.sameValue(false.toLocaleString(),'boolean');" = false := by kernel_rfl
example : accepts false true "Boolean.prototype.toString=10;assert.throws(TypeError,function(){true.toLocaleString()});" = true := by kernel_rfl
example : accepts true false "var kept=Object.prototype.toLocaleString.length;verifyNotWritable(Object.prototype.toLocaleString,'length',null,function(){return 'test'});assert.sameValue(kept,Object.prototype.toLocaleString.length);" = true := by kernel_rfl
example : accepts false true "Boolean.prototype.toString=function(){return/*\n*/typeof this};assert.sameValue(true.toLocaleString(),'boolean');" = false := by kernel_rfl

end Tests
end JsProof.Test262.ObjectLocale
