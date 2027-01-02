import FlowClassStringOverrideMethod

/-! Select the argument construction after global name resolution. The argument family need not equal the owner of the overridden method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringOverride.OverrideFlow
open Objects
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State getter)
open StringScripts.StringFlow (V Code OutcomeCode fire fires)
open StringCoercion (Frame)
open StringCoercion.ScopeFlow (heap)
open StringFactory (keys)

def argument : Family → Code V
  | .object => StringScripts.StringFlow.object (StringScripts.proto 0)
  | .array => StringCalls.ArgumentFlow.input (.list [])
  | .function => allocate.bind fun ids => .done (.object ids.1)

theorem argument_effect (family h) : effect (argument family) h = family.input h := by
  cases family with
  | object => rfl
  | array => exact StringCalls.ArgumentFlow.input_effect (.list []) h
  | function =>
    rw [argument,sequence,allocate_effect]
    rfl

def invoke (f : Frame) (mode : Bool) (family : Family) : OutcomeCode V :=
  StringHint.HintFlow.applyPlan (realm f) (methods f.methods) mode (argument family)

theorem invoke_iff {f : Frame} {family mode out t} :
    Flow.Runs machine (invoke f mode family) f.heap out t ↔
      StringHint.Applied (realm f) f.heap mode family.input (out,t) :=
  StringHint.HintFlow.apply_iff (r := realm f) fires (models f.methods) (argument_effect family)

end JsProof.Test262.StringOverride.OverrideFlow
