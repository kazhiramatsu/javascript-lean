import FlowClassStringOverridePatch

/-! The restoring Set must recover the exact data property, including the original attributes. Ordinary Get then observes the previous function. -/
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

open Conversion (toStringKey)

def recoverMethod (k : Family) (old : V) : Code Unit :=
  (Flow.MemberWrite.put fire k.id toStringKey old .assignment).bind fun _ =>
  .read fun h => fetch (h.node k.id) fun o =>
    expectTrue (decide (o.own toStringKey = some (.data old true false true)))

theorem recover_iff {k old h t} :
    Flow.Runs machine (recoverMethod k old) h () t ↔ Restored k h old t := by
  rw [recoverMethod,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨_,u,hit,after⟩
    rw [Flow.Runs.read_iff,Flow.Linear.fetching] at after
    obtain ⟨o,read,seen⟩ := after
    obtain ⟨own,rfl⟩ := (Confirms.test ..).run.mp seen
    cases (Flow.MemberWrite.put_iff fires).mp hit with
    | assignment wrote => exact ⟨wrote,o,read,of_decide_eq_true own⟩
  rintro ⟨wrote,o,read,own⟩
  exact ⟨(),t,(Flow.MemberWrite.put_iff fires).mpr (.assignment wrote),
    .read (Flow.Linear.fetching.mpr ⟨o,read,(Confirms.test ..).run.mpr ⟨decide_eq_true own,rfl⟩⟩)⟩

theorem read_back {k b old f h t} (saved : Flow.Runs machine (install k b) start old f)
    (wrote : Flow.Runs machine (recoverMethod k old) h () t) :
    Get getter t k.id toStringKey (.object k.id) 3 (.normal (.object k.method),t) := by
  rw [← (install_iff.mp saved).1]
  exact back_to_original (recover_iff.mp wrote)

end JsProof.Test262.StringOverride.OverrideFlow
