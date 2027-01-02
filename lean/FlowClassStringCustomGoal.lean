import FlowClassStringCustomCall

/-! Observe the new String wrapper on normal completion. On abrupt completion the handler compares the thrown text without allocating a wrapper. -/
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

open StringCreation.CreationFlow (verify inspect_trace)

def observe : Goal → Objects.Completion V → Flow.Linear.Code World Unit
  | .checks tests,.normal v => Flow.Series.compile (verify v) tests
  | .thrown expected,.throwValue (.primitive (.text actual)) =>
    expectTrue (decide (actual = expected))
  | _,_ => .blocked "unexpected constructor completion"

theorem observe_iff {g c h t} : Runs machine (observe g c) h () t ↔ finish h g c = some t := by
  cases g with
  | checks tests =>
    cases c with
    | normal v => exact inspect_trace.trans StringCreation.inspect_iff.symm
    | _ => exact ⟨(fun x => by cases x),fun x => by cases x⟩
  | thrown expected =>
    cases c with
    | throwValue v =>
      constructor
      · intro run
        cases v with
        | primitive d =>
          cases d with
          | text s =>
            obtain ⟨hit,rfl⟩ := (Confirms.test ..).run.mp run
            rw [finish,ite_eq_left (of_decide_eq_true hit)]
          | _ => cases run
        | _ => cases run
      intro ok
      obtain ⟨rfl,rfl⟩ := caught ok
      exact (Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩
    | _ => exact ⟨(fun x => by cases x),fun x => by cases x⟩

def consume (f : Frame) (i : ObjectId) (g : Goal) :=
  (invokePlan f i).bind (observe g)

theorem consume_iff {f i g u} :
    Runs machine (consume f i g) f.heap () u ↔
    ∃ c t, StringHint.Applied (realm f.methods) f.heap true (binding i) (c,t) ∧ Observed f i g u := by
  rw [consume,Runs.bind_iff]
  constructor
  · rintro ⟨c,t,first,seen⟩
    have ok := invoke_iff.mp first
    exact ⟨c,t,ok,(observed_iff ok).mp (observe_iff.mp seen)⟩
  rintro ⟨c,t,first,seen⟩
  exact ⟨c,t,invoke_iff.mpr first,observe_iff.mpr ((observed_iff first).mpr seen)⟩

end JsProof.Test262.StringCustom.CustomFlow
