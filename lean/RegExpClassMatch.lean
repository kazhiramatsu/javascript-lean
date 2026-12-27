import RegExpClassSet

/-!
The continuation of a greedy class repetition is the end assertion.
There is no empty operand, so the recursive calls are proper suffixes.
Try the longest available string first, including its continuation. If
that fails, the code point alternative remains available.
-/
set_option backward.match.sparseCases false
namespace JsProof.RegExp.Sets

inductive Run (p : Pattern) : List Nat → Prop where
  | endInput : Run p []
  | next {word tail} : p.Member word → Run p tail → Run p (word.points ++ tail)

def Matches (p : Pattern) (input : List Nat) : Prop :=
  ∃ w tail, input = w.points ++ tail ∧ p.Member w ∧ Run p tail

def finish (p : Pattern) : List Nat → Bool
  | [] => true
  | x :: xs =>
    (match xs with
      | y :: z :: tail =>
        y == 0xFE0F && z == 0x20E3 && p.has (.cap x) && finish p tail
      | _ => false) || (p.has (.one x) && finish p xs)

def test (p : Pattern) : List Nat → Bool
  | [] => false
  | x :: xs => finish p (x :: xs)

variable {p : Pattern} {xs : List Nat}

theorem finish_add {w : Word} (ok : p.Member w) (tail : finish p xs = true) :
    finish p (w.points ++ xs) = true := by
  have yes := (p.membership w).mpr ok
  cases w with
  | one n =>
    change finish p (n :: xs) = true
    rw [finish.eq_def]
    dsimp only
    rw [yes,tail,Bool.true_and,Bool.or_true]
  | cap n =>
    change finish p (n :: 0xFE0F :: 0x20E3 :: xs) = true
    rw [finish]
    rw [yes,tail]
    rfl

theorem Run.complete (r : Run p xs) : finish p xs = true := by
  induction r with
  | endInput => rfl
  | next ok _ ih => exact finish_add ok ih

theorem finish_sound (p : Pattern) (input : List Nat) (h : finish p input = true) :
    Run p input := by
  induction input using finish.induct with
  | case1 => exact .endInput
  | case2 x xs longer shorter =>
    rw [finish.eq_def] at h
    dsimp only at h
    rw [Bool.or_eq_true] at h
    cases h with
    | inr small =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp small
      exact .next ((p.membership _).mp one) (shorter rest)
    | inl big =>
      match xs with
      | [] | [_] => cases big
      | y :: z :: tail =>
        dsimp only at big
        rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at big
        obtain ⟨⟨⟨hy,hz⟩,cap⟩,rest⟩ := big
        have : y = 0xFE0F := Nat.eq_of_beq_eq_true hy
        have : z = 0x20E3 := Nat.eq_of_beq_eq_true hz
        subst y z
        exact .next ((p.membership _).mp cap) (longer rest)

theorem test_iff (p : Pattern) (input : List Nat) : test p input = true ↔ Matches p input := by
  constructor
  · intro yes
    cases input with
    | nil => cases yes
    | cons x rest =>
      have r := finish_sound p (x :: rest) yes
      generalize eq : x :: rest = all at r
      cases r with
      | endInput => cases eq
      | next ok tail => exact ⟨_,_,rfl,ok,tail⟩
  · rintro ⟨w,tail,rfl,ok,r⟩
    have accepts := finish_add ok r.complete
    cases w <;> exact accepts

end JsProof.RegExp.Sets
