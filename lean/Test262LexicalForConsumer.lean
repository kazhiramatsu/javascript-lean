import Test262LexicalForProbe

/-!
The verification loop has a separate lexical counter. Every successful source assertion advances it, and the first failed pair stops the body before either the copy or increment. Exact costs and state are determined by the ClassicFor machine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LexicalFor
open JumpLet (Frame)
open ClassicFor (Loop Tick Execution Trace)

def cursor : Nat → Frame
  | 0 => (origin 0).copy
  | n+1 => advance (cursor n)

theorem cursor_index (n : Nat) : (cursor n).index = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cursor,(next (cursor n)).2.2.1,ih]

def consumer (p : Program) : Loop Frame :=
  ⟨ClassicFor.skip,fun s => (.ok (),s.copy),
   fun s => (.ok (flag (decide (s.index < p.n))),s),
   fun s => (if pass p s.index then .normal (some .undef) else .raised (.test none),s),
   fun s => (.ok (),s.bump 0)⟩

def finished (n : Nat) : ClassicFor.Final Frame :=
  ⟨.test,.normal (some .undef),cursor n⟩

def failure (n : Nat) : ClassicFor.Final Frame :=
  ⟨.body,.raised (.test none),cursor n⟩

def visits (p : Program) : Nat → Bool
  | 0 => true
  | i+1 => visits p i && pass p i

variable {p : Program} {i k : Nat}

theorem all_before : visits p i = true ↔ ∀ j, j < i → pass p j = true := by
  induction i with
  | zero => exact ⟨fun _ j h => False.elim (Nat.not_lt_zero j h),fun _ => rfl⟩
  | succ i ih =>
    rw [visits,Bool.and_eq_true,ih]
    constructor
    · intro both j small
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ small) with eq | lt
      · rw [eq];exact both.2
      · exact both.1 _ lt
    · intro h
      exact ⟨fun j lt => h _ (Nat.lt_succ_of_lt lt),h i (Nat.lt_succ_self _)⟩

theorem first_error (bad : visits p i = false) :
    ∃ j, j < i ∧ visits p j = true ∧ pass p j = false := by
  induction i with
  | zero => cases bad
  | succ i ih =>
    cases earlier : visits p i with
    | true =>
      rw [visits,earlier,Bool.true_and] at bad
      exact ⟨i,Nat.lt_succ_self _,earlier,bad⟩
    | false =>
      obtain ⟨j,lt,ok,err⟩ := ih earlier
      exact ⟨j,Nat.lt_succ_of_lt lt,ok,err⟩

theorem entering (h : i < p.n) :
    (consumer p).test (cursor i) = (.ok (flag true),cursor i) := by
  unfold consumer
  dsimp only
  rw [cursor_index,decide_eq_true h]

theorem advance_ok (h : i < p.n) (ok : pass p i = true) :
    Tick (consumer p) [] .undef (cursor i) (.more .undef (cursor (i+1))) := by
  refine .loop (e := .normal (some .undef)) (u := cursor i) (w := (cursor i).copy)
    (entering h) rfl ?_ rfl rfl rfl
  unfold consumer
  dsimp only
  rw [cursor_index,ok,ite_eq_left rfl]

theorem reach {out} (ok : visits p i = true) (bound : i ≤ p.n)
    (tail : Trace (consumer p) [] k (.more .undef (cursor i)) out) :
    Execution (consumer p) [] (k+i) (origin 0) out := by
  induction i generalizing k with
  | zero => exact ⟨_,.ready rfl rfl,tail⟩
  | succ i ih =>
    rw [visits,Bool.and_eq_true] at ok
    have earlier := ih ok.1 (Nat.le_of_lt bound)
      (.next (advance_ok bound ok.2) tail)
    rw [Nat.add_assoc,Nat.add_comm 1 i] at earlier
    exact earlier

theorem completed (ok : visits p p.n = true) :
    Execution (consumer p) [] (p.n+1) (origin 0) (finished p.n) := by
  rw [Nat.add_comm]
  refine reach ok (Nat.le_refl _) (.next (.no (a := flag false) ?_ rfl) .done)
  unfold consumer
  dsimp only
  rw [cursor_index,decide_eq_false (Nat.lt_irrefl _)]

theorem interrupted (ok : visits p i = true) (h : i < p.n) (bad : pass p i = false) :
    Execution (consumer p) [] (i+1) (origin 0) (failure i) := by
  rw [Nat.add_comm]
  refine reach ok (Nat.le_of_lt h) (.next (.stop (e := .raised (.test none)) (u := cursor i)
    (entering h) rfl ?_ rfl) .done)
  unfold consumer
  dsimp only
  rw [cursor_index,bad]
  rfl

theorem visits_iff : visits p p.n = true ↔
    Execution (consumer p) [] (p.n+1) (origin 0) (finished p.n) := by
  refine ⟨completed,?_⟩
  intro h
  cases ok : visits p p.n with
  | true => rfl
  | false =>
    obtain ⟨i,lt,earlier,bad⟩ := first_error ok
    have eq := (h.deterministic (interrupted earlier lt bad)).2
    cases eq

end JsProof.Test262.LexicalFor
