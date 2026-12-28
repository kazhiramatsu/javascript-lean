import Test262ClassicForContinueTransfer
import Test262ClassicForContinueDeferred

/-!
A continue targeting the outer label cannot perform the inner copy or increment. Its value comes from the surrounding if. The outer loop accepts this completion and performs the outer copy before the next increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForContinue
open ClassicFor (Execution)
open ClassicForLabel (Falling Preserves scan)
open ForOf (Exit Scalar)

def innerBody (s : State) : Exit × State :=
  if s.i.value < s.j.value then (.next (some "outer") (some .undef),s)
  else (.normal (some (.num (s.callbacks.length+1))),pair s)

def inner (limit : Nat) : Plan State where
  init s := {s with j := s.j.restart}
  copy s := {s with j := s.j.copy}
  test s := limit - s.j.value
  body := innerBody
  increment s := {s with j := s.j.bump}
  labels := []

theorem falls (limit) : Falling (inner limit).counter := by
  intro s active _
  change limit - ((innerBody s).2.j.value+1) + 1 = limit - s.j.value
  rw [innerBody]
  split <;> exact remaining active

theorem outer_kept (limit) : Preserves (inner limit).counter State.i := by
  refine ⟨fun _ => rfl,?_,fun _ => rfl⟩
  intro s
  change (innerBody s).2.i = s.i
  rw [innerBody]
  split <;> rfl

def Escapes (exit : Exit) : Prop :=
  exit = .next (some "outer") (some .undef) ∨ ∃ x, exit = .normal (some x)

theorem propagates (limit fuel : Nat) (v : Scalar) (s : State) :
    Escapes (scan (inner limit).counter fuel v s).final.exit := by
  induction fuel generalizing v s with
  | zero => exact .inr ⟨v,rfl⟩
  | succ n ih =>
    rw [scan]
    have expose : (inner limit).counter.body s = innerBody s := rfl
    rw [expose,innerBody]
    cases h : decide (s.i.value < s.j.value) with
    | true => rw [ite_eq_left (of_decide_eq_true h)];exact .inl rfl
    | false => rw [ite_eq_right (of_decide_eq_false h)];exact ih _ _

def nested (limit : Nat) (s : State) := ((inner limit).run s).final.statement

theorem escape (limit : Nat) (s : State) :
    (nested limit s).1.continues ["outer"] = true ∧ (nested limit s).2.i = s.i := by
  refine ⟨?_,(outer_kept limit).run s⟩
  change ((scan _ _ _ _).final.exit.finish).continues ["outer"] = true
  rcases propagates limit ((inner limit).counter.left ((inner limit).counter.init s))
      .undef ((inner limit).counter.init s) with abrupt | ⟨_,ok⟩
  · rw [abrupt];rfl
  · rw [ok];rfl

theorem nested_execution (limit : Nat) (s : State) :
    ∃ n r, n ≤ limit+1 ∧ Execution (inner limit).loop [] n s r ∧
      r.statement = nested limit s :=
  ⟨_,_,ClassicForLabel.rank_limit (falls limit) s,execution (falls limit) s,rfl⟩

theorem leave_now (s : State) (past : s.i.value < s.j.value) (v : Scalar) (n limit : Nat) :
    let frame := scan (inner limit).counter (n+1) v s
    frame.tests = 1 ∧ frame.final.state = s ∧
    frame.final.exit.continues [] = false ∧ frame.final.exit.continues ["outer"] = true := by
  dsimp only
  rw [scan]
  have expose : (inner limit).counter.body s = innerBody s := rfl
  rw [expose,innerBody,ite_eq_left past]
  exact ⟨rfl,rfl,rfl,rfl⟩

end JsProof.Test262.ClassicForContinue
