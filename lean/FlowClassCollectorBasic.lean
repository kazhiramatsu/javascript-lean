import FlowClassLinearScope
import ObjectPostTestBounded

/-! A post-test body controls repetition in the resulting state. The terminal action does not take another step. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.PostSchedule
open Objects.PostTest (Action Within Ran run)
variable {S Q R A : Type} {sys : System S Q R} {body : Plan S Q R (Action A)}
  {h t : S} {a : A} {n : Nat} {relation : S → Action A → S → Prop}

def schedule (body : Plan S Q R (Action A)) : Nat → Plan S Q R A
  | 0 => .blocked "post-test loop budget"
  | n+1 => body.bind fun
    | .exit result => .done result
    | .again => schedule body n

theorem within_iff (step : ∀ {h action t}, Runs sys body h action t ↔ relation h action t) :
    Runs sys (schedule body n) h a t ↔ Within relation n h a t := by
  induction n generalizing h with
  | zero => exact ⟨fun no => (by cases no),fun no => (by cases no)⟩
  | succ n ih =>
    rw [schedule,Runs.bind_iff]
    constructor
    · rintro ⟨out,u,first,tail⟩
      cases out with
      | exit value => cases tail;exact .stop (step.mp first)
      | again => exact .next (step.mp first) (ih.mp tail)
    intro all
    cases all with
    | stop final => exact ⟨.exit a,t,step.mpr final,.done⟩
    | next first tail => exact ⟨.again,_,step.mpr first,ih.mpr tail⟩

theorem trace_iff {expansion : Expansion S Q R}
    (step : ∀ {h action t}, Runs (plain expansion) body h action t ↔ relation h action t) :
    (∃ n, VM.Trace expansion (VM.start (schedule body n) h) (VM.start (.done a) t)) ↔
      Ran relation h a t := by
  constructor
  · rintro ⟨_,run⟩
    exact Objects.PostTest.erase ((within_iff step).mp (VM.execution_iff.mp run))
  intro ok
  obtain ⟨n,all⟩ := Objects.PostTest.finite ok
  exact ⟨n,VM.execution_iff.mpr ((within_iff step).mpr (all n (Nat.le_refl _)))⟩

end JsProof.Flow.PostSchedule
