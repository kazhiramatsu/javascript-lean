import FlowClassRegExpGuardRange
import FlowClassRegExpModifierRows

/-! Interval probes include the failing comparison after the final read.
    An entire probe list reuses the actual exec result and heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpGuard.GuardFlow
open Objects
open Values (Text Number)
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code)
open RegExpCore (AnswerId)
open RegExpMatch.AccessFlow (load load_effect)
open StringFlags (Realm Scope)
open RegExpModifier.ModifierFlow (createPlan create_iff reconstruct scopeAfter)
open RegExpContext.ContextFlow (heapCell Plan)

def observe (a : AnswerId) : Probe → Code Unit
  | .entry i s => entry a i s
  | .interval lo hi s =>
    (expectTrue (decide (lo ≤ hi ∧ hi < 1024))).bind fun _ =>
      visit a s hi lo ((hi+1)-lo)

theorem observe_iff {h a q t} :
    Runs machine (observe a q) h () t ↔ Checked h a q ∧ t = h := by
  cases q with
  | entry =>
    rw [observe,entry_iff]
    constructor
    · exact fun ⟨seen,eq⟩ => ⟨.entry seen,eq⟩
    rintro ⟨yes,eq⟩
    cases yes with
    | entry ok => exact ⟨ok,eq⟩
  | interval lo hi s =>
    rw [observe,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,test,rest⟩
      obtain ⟨eq,rfl⟩ := (Confirms.test _ _).run.mp test
      obtain ⟨lower,upper⟩ := of_decide_eq_true eq
      obtain ⟨all,same⟩ := (visit_iff (Nat.le_trans upper (by decide))
        (Nat.add_sub_of_le (Nat.le_trans lower (Nat.le_succ _)))).mp rest
      exact ⟨.interval lower upper all,same⟩
    rintro ⟨seen,same⟩
    cases seen with
    | interval lower upper all =>
      exact ⟨_,_,(Confirms.test _ _).run.mpr ⟨decide_eq_true ⟨lower,upper⟩,rfl⟩,
        (visit_iff (Nat.le_trans upper (by decide))
          (Nat.add_sub_of_le (Nat.le_trans lower (Nat.le_succ _)))).mpr ⟨all,same⟩⟩

theorem probes_iff {h a qs t} :
    Runs machine (Flow.Series.compile (observe a) qs) h () t ↔ Checks h a qs ∧ t = h := by
  induction qs generalizing t with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => ⟨.nil,eq.symm⟩,fun ⟨_,eq⟩ => eq.symm⟩
  | cons q qs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,more⟩
      obtain ⟨hit,rfl⟩ := observe_iff.mp one
      obtain ⟨all,eq⟩ := ih.mp more
      exact ⟨.cons hit all,eq⟩
    rintro ⟨proof,eq⟩
    cases proof with
    | cons first rest =>
      exact ⟨_,observe_iff.mpr ⟨first,rfl⟩,ih.mpr ⟨rest,eq⟩⟩

end JsProof.Test262.RegExpGuard.GuardFlow
