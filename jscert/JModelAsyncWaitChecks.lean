import JModelAsyncWaitInput
import FlowSeries

/-!
Pure checks can run in order with any preserved word. In particular,
each immediate probe reads the original zero cell before validating
the async flag and the text result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitChecks
open Test262 Test262.AtomicImmediate
open Flow.Linear (Code machine insist)
open AsyncWaitInput (guard_iff)
variable {W A : Type} {s t : W} {items : List A}
  {env : Environment} {probe : Probe} {probes : List Probe} {word : Nat}

theorem every {read : A → Code W Unit} {P : A → Prop}
    (stable : ∀ x t, Flow.Runs machine (read x) s () t ↔ P x ∧ s = t) :
    Flow.Runs machine (Flow.Series.compile read items) s () t ↔
      (∀ x ∈ items, P x) ∧ s = t := by
  induction items with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => ⟨fun _ h => (by cases h),eq⟩,And.right⟩
  | cons x xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨mid,one,more⟩
      obtain ⟨first,eq⟩ := (stable x mid).mp one
      subst mid
      obtain ⟨tail,last⟩ := ih.mp more
      refine ⟨?_,last⟩
      intro y m
      cases m with
      | head => exact first
      | tail _ hit => exact tail _ hit
    · rintro ⟨all,eq⟩
      exact ⟨s,(stable _ _).mpr ⟨all _ (.head _),rfl⟩,
        ih.mpr ⟨fun _ mem => all _ (.tail _ mem),eq⟩⟩

def inspect (env : Environment) (p : Probe) : Code Nat Unit :=
  (AsyncWaitInput.read env p.query).bind fun r =>
    insist p.enabled (insist (decide (r.answer.string = p.expected.string)) (.done ()))

theorem inspect_iff :
    Flow.Runs machine (inspect env probe) 0 () word ↔ probe.Checked env ∧ 0 = word := by
  rw [inspect,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨r,v,answer,h⟩
    obtain ⟨response,eq⟩ := AsyncWaitInput.read_iff.mp answer
    obtain ⟨yes,check⟩ := guard_iff.mp h
    obtain ⟨text,done⟩ := guard_iff.mp check
    exact ⟨⟨yes,r,response,of_decide_eq_true text⟩,eq.trans (Flow.Runs.done_iff.mp done).2⟩
  · rintro ⟨⟨yes,r,response,text⟩,rfl⟩
    exact ⟨r,0,AsyncWaitInput.read_iff.mpr ⟨response,rfl⟩,guard_iff.mpr ⟨yes,
      guard_iff.mpr ⟨decide_eq_true text,.done⟩⟩⟩

def Direct (env : Environment) (probes : List Probe) :=
  Flow.Runs machine (Flow.Series.compile (inspect env) probes) 0 () 0

theorem direct_iff : Direct env probes ↔ Good env probes :=
  (every (P := Probe.Checked env) (fun _ _ => inspect_iff)).trans (and_iff_left rfl)

theorem serial (h : Direct env probes) (little : Bool) :
    AtomicCell.Serial (fmt env.layout) (area env.layout little)
      (probes.map fun _ => inspected env.layout 0) Objects.DataViews.zeros Objects.DataViews.zeros :=
  (direct_iff.mp h).bytes little

end JsProof.JSCert.Registered.AsyncWaitChecks
