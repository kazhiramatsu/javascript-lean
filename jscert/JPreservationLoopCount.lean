import JPreservationLoopSchedule

/-!
The body count is an observable property of these certificates.
Two schedules cannot disagree about the selected branch, next store,
completion payload or iteration count.
-/
namespace JsProof.JSCert.Typed.Invariant.Loop
open Concrete Total Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {cfg : Input} {s c l e p v t r out : T}
variable {u w a q : T} {m n : Nat}

theorem tests_agree {b d : Bool} (first : Branch.Test cfg s c e t b)
    (second : Branch.Test cfg s c e u d) : t = u ∧ b = d := by
  let st : St := ⟨s,first.start⟩
  let cx : Ctx := ⟨c,first.env⟩
  let expr : Branch.Expr := ⟨e,first.expression⟩
  have seen := first.invoke (st := st) (cx := cx) (p := expr) rfl rfl rfl
  have same := (second.characterize (st := st) (cx := cx) (p := expr) rfl rfl rfl).mp seen
  exact Branch.read_receipt same

theorem Iteration.unique (first : Iteration cfg s c e p u r) (second : Iteration cfg s c e p w a) :
    u = w ∧ r = a := by
  obtain ⟨_,test,body⟩ := first.active
  obtain ⟨_,other,next⟩ := second.active
  cases (tests_agree test other).1
  exact pair_args (T.node.inj (next.force body.witness)).2

theorem Iteration.active_only (step : Iteration cfg s c e p u r)
    (idle : Branch.Test cfg s c e t false) : False := by
  obtain ⟨_,test,_⟩ := step.active
  cases (tests_agree test idle).2

theorem Iteration.same_mode (first : Iteration cfg s c e p u r) (second : Iteration cfg s c e p w a)
    (l : T) : mode l r = mode l a :=
  congrArg (mode l) (first.unique second).2

theorem Schedule.count_unique (h : Schedule cfg c l e p s v n t q)
    (other : Schedule cfg c l e p s v m w a) : n = m := by
  induction h generalizing m w a with
  | halt test =>
    cases other with
    | halt => rfl
    | finish step _ | escape step _ | more step _ _ => exact False.elim (step.active_only test)
  | finish step selected | escape step selected =>
    cases other with
    | halt idle => exact False.elim (step.active_only idle)
    | finish | escape => rfl
    | more next again _ => cases selected.symm.trans ((step.same_mode next _).trans again)
  | more step repeatMode _ ih =>
    cases other with
    | halt idle => exact False.elim (step.active_only idle)
    | finish next selected | escape next selected =>
      cases repeatMode.symm.trans ((step.same_mode next _).trans selected)
    | more next _ tail =>
      obtain ⟨rfl,rfl⟩ := step.unique next
      exact congrArg Nat.succ (ih tail)

theorem Schedule.unique (h : Schedule cfg c l e p s v n t q)
    (other : Schedule cfg c l e p s v m w a) (ready : Ready s c l e p v) :
    n = m ∧ t = w ∧ q = a := by
  have actual : Runs cfg s c (head l e p v) (done t q) := (h.runs_iff ready).mpr rfl
  exact ⟨h.count_unique other,pair_args (T.node.inj ((other.runs_iff ready).mp actual)).2⟩

end JsProof.JSCert.Typed.Invariant.Loop
