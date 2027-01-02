import FlowClassStringCustomClosure

/-! The observed conversion must be the one completed by the same invocation. Determinism ties the two existential witnesses together before the final checks. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (V fire fires)
open StringOverride (Declared declare)
open StringOverride.OverrideFlow (allocate allocate_iff)
open StringFactory (keys)

open Objects.Strings.Creation (Executed deterministic)

def invokePlan (f : Frame) (i : ObjectId) :=
  StringHint.HintFlow.applyPlan (realm f.methods) (methods f.methods) true (.done (.object i))

theorem invoke_iff {f : Frame} {i c t} : Runs machine (invokePlan f i) f.heap c t ↔
    StringHint.Applied (realm f.methods) f.heap true (binding i) (c,t) :=
  StringHint.HintFlow.apply_iff (r := realm f.methods) fires (models f.methods)
    (x := .done (.object i)) (arg := binding i) (fun _ => rfl)

theorem executed {f : Frame} {i c t}
    (ok : StringHint.Applied (realm f.methods) f.heap true (binding i) (c,t)) :
    Executed (realm f.methods) f.heap true (.supplied (.object i) none) (c,t) := by
  obtain ⟨_,_,_,_,read,arg,_,conv,last⟩ := ok
  cases StringMutation.get_state read
  cases arg
  exact ⟨_,.string (.inl rfl) conv,last⟩

theorem observed_iff {f : Frame} {i c t g u}
    (ok : StringHint.Applied (realm f.methods) f.heap true (binding i) (c,t)) :
    finish t g c = some u ↔ Observed f i g u := by
  refine ⟨observed ok.run,?_⟩
  intro seen
  have first := executed ok
  cases seen with
  | normal conv boxed checks =>
    have eq := deterministic first ⟨_,.string (.inl rfl) conv,.instanceValue boxed⟩
    cases eq
    exact StringCreation.inspect_iff.mpr checks
  | thrown conv =>
    have eq := deterministic first ⟨_,.string (.inl rfl) conv,.thrown⟩
    cases eq
    rw [finish,ite_eq_left rfl]

end JsProof.Test262.StringCustom.CustomFlow
