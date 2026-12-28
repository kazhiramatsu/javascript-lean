import Test262LexicalForStore

/-!
The shared ClassicFor trace checks initialization and cloning, all n successful steps, and the final failed test including any effects of its left comma operand. Both lists of retained functions reach the same test boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalFor
open ClassicFor (Execution Final Tick Trace)
open ForOf (Scalar)

def savedSlot (p : Phase) (s : State) (v : Scalar) :=
  (ForOf.Exit.normal (pushed p (s.transform (condition p)))).carried v

theorem step {p s v limit} (inside : s.a.current.index < limit) :
    Tick (loop p limit) [] v s (.more (savedSlot p s v) (advanceState p s)) := by
  let c := s.transform (condition p)
  let b := c.transform (statement p)
  let u := b.transform copy
  have enter : (loop p limit).test s = (.ok (flag true),c) := by
    unfold loop
    dsimp only
    rw [decide_eq_true inside]
  refine .loop (e := .normal (pushed p c)) (u := b) (w := u) enter rfl rfl rfl rfl ?_
  obtain ⟨a,extra⟩ := s
  cases extra <;> rfl

theorem stopped {p s v limit} (outside : s.a.current.index = limit) :
    Tick (loop p limit) [] v s (.done ⟨.test,.normal (some v),finalState p 0 s⟩) := by
  rw [final_zero]
  refine .no (a := flag false) ?_ rfl
  unfold loop
  dsimp only
  rw [outside,decide_eq_false (Nat.lt_irrefl _)]

theorem trace (p : Phase) (limit n : Nat) (s : State) (v : Scalar)
    (atEnd : s.a.current.index+n = limit) :
    ∃ last, Trace (loop p limit) [] (n+1) (.more v s)
      ⟨.test,.normal (some last),finalState p n s⟩ := by
  induction n generalizing s v with
  | zero => exact ⟨v,.next (stopped atEnd) .done⟩
  | succ n ih =>
    have inside : s.a.current.index < limit := by
      rw [← atEnd];exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    have move : (advanceState p s).a.current.index+n = limit := by
      change (LexicalFor.move p s.a).current.index+n = _
      rw [current_move,(next s.a.current).2.2.1,Nat.add_assoc,Nat.add_comm 1 n]
      exact atEnd
    obtain ⟨last,rest⟩ := ih _ (savedSlot p s v) move
    rw [final_succ] at rest
    exact ⟨last,.next (step inside) rest⟩

def series (p : Phase) (n offset : Nat) := result p n (copy (initial offset))

def final (p : Phase) (n : Nat) (second : Option Nat) : State :=
  ⟨series p n 0,second.map (series p n)⟩

theorem execution (p : Phase) (n : Nat) (second : Option Nat) :
    ∃ last, Execution (loop p n) [] (n+1) (start second)
      ⟨.test,.normal (some last),final p n second⟩ := by
  let entry := (start second).transform copy
  obtain ⟨last,run⟩ := trace p n n entry .undef (Nat.zero_add n)
  have done : finalState p n entry = final p n second := by
    unfold entry
    cases second <;> rfl
  rw [done] at run
  exact ⟨last,_,.ready rfl rfl,run⟩

def answers (s : Local) := s.saved.map (invoke s.current)

theorem history (p : Phase) (n offset : Nat) :
    answers (series p n offset) = forecast p offset n 0 :=
  observations (starts offset) p n

theorem length (p : Phase) (n offset : Nat) :
    (series p n offset).saved.length = size p n :=
  count p (capture (origin offset)) n (origin offset).copy

end JsProof.Test262.LexicalFor
