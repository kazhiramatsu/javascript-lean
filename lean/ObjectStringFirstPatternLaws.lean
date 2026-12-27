import ObjectStringFirstPattern

/-! Position and input determine the match. The miss case rules out
every start and the hit case rules out every earlier start. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.FirstPattern
open Values (Text)
open Sticky (Pattern Rule Matched)

def Accepts : Pattern → Text → Text → Prop
  | .empty,s,t => t = s
  | .rule r,s,t => Matched r s t

def At (p : Pattern) (s : Text) (i : Nat) := ∃ t, Accepts p (s.drop i) t

def Found (p : Pattern) (s : Text) (i : Nat) (value : Text) : Prop :=
  (∃ tail, Accepts p (s.drop i) tail ∧ value ++ tail = s.drop i) ∧
  i + value.length ≤ s.length ∧ (∀ j, j < i → ¬At p s j)

def Correct (p : Pattern) (s : Text) : Result → Prop
  | .miss => ∀ i, ¬At p s i
  | .hit i value => Found p s i value

variable {s v : Text} {r : Rule} {p : Pattern} {i : Nat} {result : Result}

theorem rejected (no : r.atom.accepts c = false) (s : Text) : ¬At (.rule r) (c :: s) 0 := by
  rintro ⟨tail,step⟩
  change Matched r (c :: s) tail at step
  have bad := step.exact.1
  rw [no] at bad
  cases bad

theorem retried (no : r.atom.accepts c = false) (ok : Correct (.rule r) s result) :
    Correct (.rule r) (c :: s) result.advance := by
  cases result with
  | miss =>
    intro i
    cases i with
    | zero => exact rejected no _
    | succ k => exact ok k
  | hit i v =>
    obtain ⟨matched,bound,early⟩ := ok
    refine ⟨matched,?_,?_⟩
    · rw [Nat.succ_add]
      exact Nat.succ_le_succ bound
    · intro j lt
      cases j with
      | zero => exact rejected no _
      | succ k => exact early k (Nat.lt_of_succ_lt_succ lt)

theorem Attempt.correct (ok : Attempt r s result) : Correct (.rule r) s result := by
  induction ok with
  | exhausted =>
    rintro i ⟨tail,step⟩
    change Matched r ([].drop i) tail at step
    rw [List.drop_nil] at step
    cases step
  | retry no _ ih => exact retried no ih
  | @found c rest tail matchProof =>
    have eq := matchedSuffix matchProof
    refine ⟨⟨tail,matchProof,eq⟩,?_,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
    rw [Nat.zero_add]
    have size := congrArg List.length eq
    rw [List.length_append] at size
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq size)

theorem Executed.correct (ok : Executed p s result) : Correct p s result := by
  cases ok with
  | empty => exact ⟨⟨_,rfl,rfl⟩,Nat.zero_le _,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  | rule tries => exact tries.correct

theorem earliest (ok : Executed p s (.hit i v)) :
    At p s i ∧ i ≤ s.length ∧ (∀ j, j < i → ¬At p s j) := by
  obtain ⟨⟨tail,hit,_⟩,bound,early⟩ := ok.correct
  exact ⟨⟨tail,hit⟩,Nat.le_trans (Nat.le_add_right ..) bound,early⟩

theorem miss_iff : exec p s = .miss ↔ ∀ i, ¬At p s i := by
  constructor
  · intro failed
    exact (exec_iff.mp failed).correct
  · intro absent
    cases eq : exec p s with
    | miss => rfl
    | hit i v => exact False.elim (absent i (earliest (exec_iff.mp eq)).1)

end JsProof.Objects.Strings.FirstPattern
