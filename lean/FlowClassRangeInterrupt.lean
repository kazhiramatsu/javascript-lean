import FlowClassRangeRun

/-! An abrupt method either stopped during setup or stopped within
    a concrete schedule. In both directions the same output heap is
    attached to the operation which actually failed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.RangeSchedule
open Objects
open Objects.ArrayRange (Action Request Ops Offset)
open ObjectEffect (Code next chain)
open Effect (Implements)
variable {S Q R : Type} {sys : System (Heap S) Q R}
variable {m : Methods S Q R} {ops : Ops S}

def Failed (sys : System (Heap S) Q R) (m : Methods S Q R) (r : Request)
    (budget : Nat) (h : Heap S) (status : Objects.Completion Objects.Value) (t : Heap S) : Prop :=
  Runs sys (prepare m r) h (status.map (fun _ => .done .undef)) t ∨
    ∃ plan start before a after prior,
      Runs sys (prepare m r) h (.normal plan) start ∧
      plan.work ≤ budget ∧ plan.script = before ++ a :: after ∧
      Runs sys (walk m before) start (.normal ()) prior ∧
      Runs sys (action m a) prior (status.map fun _ => ()) t

theorem abrupt (ok : Models sys m ops) {h r budget status t}
    (notNormal : ∀ v, status ≠ .normal v) :
    Runs sys (invoke m r budget) h status t ↔ Failed sys m r budget h status t := by
  rw [invoke_iff ok,ArrayRange.invoke_iff]
  constructor
  · rintro ⟨cost,run,limit⟩
    generalize eq : (status,t) = result at run
    cases run with
    | typeError hit | thrown hit =>
      cases eq
      exact .inl ((prepare_iff ok r).mpr hit)
    | @ready start p outcome ready work =>
      obtain ⟨out,finish⟩ := outcome
      obtain ⟨same,heap⟩ := Prod.mk.inj eq
      cases heap
      have bad : out ≠ .normal () := by
        intro good
        rw [good] at same
        exact notNormal p.answer same
      obtain ⟨before,a,after,prior,path,prefixRun,stop⟩ := work.committed bad
      refine .inr ⟨p,start,before,a,after,prior,(prepare_iff ok r).mpr ready,
        ?_,path,(steps ok).mpr prefixRun,(action_iff ok a).mpr ?_⟩
      · rw [ArrayRange.work_exact] at limit
        exact limit
      · rw [same]
        cases out with
        | normal token => cases token; exact False.elim (bad rfl)
        | _ => exact stop
  · intro stopped
    rcases stopped with setup|⟨p,start,before,a,after,prior,ready,room,path,early,last⟩
    · cases status with
      | normal v => exact False.elim (notNormal v rfl)
      | typeError => exact ⟨0,.typeError ((prepare_iff ok r).mp setup),Nat.zero_le _⟩
      | throwValue => exact ⟨0,.thrown ((prepare_iff ok r).mp setup),Nat.zero_le _⟩
    · have bad : (status.map fun _ => ()) ≠ .normal () := by
        cases status with
        | normal v => exact False.elim (notNormal v rfl)
        | _ => intro eq; cases eq
      have entire := failure ok early last bad after
      rw [← path] at entire
      have exec := ArrayRange.Executes.ready ((prepare_iff ok r).mp ready) ((steps ok).mp entire)
      refine ⟨p.script.length,?_,by rw [ArrayRange.work_exact]; exact room⟩
      cases status with
      | normal v => exact False.elim (notNormal v rfl)
      | _ => exact exec

end JsProof.Flow.RangeSchedule
