import Test262CompoundName
import Test262Reflexivity

/-!
Small synthetic regressions. Original files are checked in CI.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.CompoundName
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 2000000
#print axioms JsProof.Test262.CompoundName.lexAll
#print axioms JsProof.Test262.CompoundName.parse
#print axioms JsProof.Test262.CompoundName.Program.check
#print axioms JsProof.Test262.CompoundName.fresh
#print axioms JsProof.Test262.CompoundName.cell
#print axioms JsProof.Test262.CompoundName.read_back
#print axioms JsProof.Test262.CompoundName.initial_get
#print axioms JsProof.Test262.CompoundName.short
#print axioms JsProof.Test262.CompoundName.named
#print axioms JsProof.Test262.CompoundName.allocation
#print axioms JsProof.Test262.CompoundName.assigned
#print axioms JsProof.Test262.CompoundName.assigned_value
#print axioms JsProof.Test262.CompoundName.descriptor
#print axioms JsProof.Test262.CompoundName.observation
#print axioms JsProof.Test262.CompoundName.continued
#print axioms JsProof.Test262.CompoundName.run_iff
#print axioms JsProof.Test262.CompoundName.exactly
#print axioms JsProof.Test262.CompoundName.check_iff
#print axioms JsProof.Test262.CompoundName.pass
def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.check
  | _ => false

theorem assign_regular : accepted
    "var target = false; target ||= function(){}; assert.sameValue(target.name,'target');" =
    true := by kernel_rfl
theorem assign_arrow : accepted
    "var key$ = 2n; key$ &&= () /*ok*/ => {}; assert.sameValue(key$.name,'key$','ok');" =
    true := by kernel_rfl
theorem assign_class : accepted
    "var t_0 = null; t_0 ??= class {}; assert.sameValue(t_0.name,'t_0');" =
    true := by kernel_rfl

theorem no_short : accepted
    "var y = 0; y ??= () => {}; assert.sameValue(y.name,'y');" = false := by kernel_rfl
theorem no_rebinding : accepted
    "var y = null; x ??= class {}; assert.sameValue(y.name,'y');" = false := by kernel_rfl
theorem no_named : accepted
    "var y = 0; y ||= function f(){}; assert.sameValue(y.name,'y');" = false := by kernel_rfl
theorem no_wrong : accepted
    "var y = 0; y ||= () => {}; assert.sameValue(y.name,'z');" = false := by kernel_rfl
theorem no_arrow_line : accepted
    "var y = 0; y ||= () /*\n*/ => {}; assert.sameValue(y.name,'y');" = false := by kernel_rfl
theorem no_builtin : accepted
    "var assert = 0; assert ||= class {}; assert.sameValue(assert.name,'assert');" =
    false := by kernel_rfl
theorem no_numeric : accepted
    "var y = 0; y += function(){}; assert.sameValue(y.name,'y');" = false := by kernel_rfl
end JsProof.Test262.CompoundName
