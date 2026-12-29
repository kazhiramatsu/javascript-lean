import Test262NumericPrefix
import NumberOrder

/-!
Counted for loops on exact nonnegative integer counters, with a proof that each test and update stays in the exact range.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericSpaces
open JsProof.Values
open NumericPrefix (Policy reject Probe Expected Call)

/-- Indices start at lo, include lo, and stop before stop. -/
def checks (test : Nat → Bool) (i : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test i && checks test (i+1) n

theorem checks_iff (test : Nat → Bool) (i n : Nat) :
    checks test i n = true ↔ ∀ j, i ≤ j → j < i+n → test j = true := by
  induction n generalizing i with
  | zero =>
    exact ⟨fun _ _ left right => False.elim (Nat.not_lt_of_ge left right),fun _ => rfl⟩
  | succ n ih =>
    have e : i+n.succ = (i+1)+n := by rw [Nat.succ_add,Nat.add_succ]
    rw [checks,Bool.and_eq_true,ih,e]
    constructor
    · rintro ⟨atI,rest⟩ j lo hi
      cases Nat.eq_or_lt_of_le lo with
      | inl eq => exact eq ▸ atI
      | inr step => exact rest _ step hi
    · intro all
      exact ⟨all i (Nat.le_refl _) (Nat.le_add_right _ _),
        fun j h => all j (Nat.le_trans (Nat.le_succ i) h)⟩

/-- Program steps, including the terminating false test. The incremented
counter is represented exactly as a finite binary64 number at every step. -/
inductive Steps (ok : Nat → Prop) (stop : Nat) : Nat → Prop where
  | done (test : (Number.ofNat stop).lt (.ofNat stop) = false)
      (last : (Number.ofNat stop).finiteUnits = some (false,stop*2^1074)) : Steps ok stop stop
  | next (i : Nat) (test : (Number.ofNat i).lt (.ofNat stop) = true)
      (atI : ok i) (step : (Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074))
      (rest : Steps ok stop (i+1)) : Steps ok stop i

theorem Steps.bounds (run : Steps ok stop i) :
    i ≤ stop ∧ ∀ j, i ≤ j → j < stop → ok j := by
  induction run with
  | done => exact ⟨Nat.le_refl _,fun _ h t => False.elim (Nat.not_lt_of_ge h t)⟩
  | next i _ atI _ _ ih =>
    refine ⟨Nat.le_trans (Nat.le_succ i) ih.1,?_⟩
    intro j h t
    cases Nat.eq_or_lt_of_le h with
    | inl e => exact e ▸ atI
    | inr lt => exact ih.2 j lt t

theorem Steps.complete (ok : Nat → Prop) (i n : Nat) (small : i+n ≤ 2^53)
    (each : ∀ j, i ≤ j → j < i+n → ok j) : Steps ok (i+n) i := by
  induction n generalizing i with
  | zero =>
    exact .done (by rw [Number.natural_lt small small]; exact decide_eq_false (Nat.lt_irrefl _))
      (Number.natural_exact small)
  | succ n ih =>
    have eq : i+n.succ = (i+1)+n := by rw [Nat.succ_add,Nat.add_succ]
    rw [eq] at small each ⊢
    have lt : i < (i+1)+n := Nat.le_add_right _ _
    exact .next i (by rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt lt) small) small]
                      exact decide_eq_true lt)
      (each i (Nat.le_refl _) lt) (Number.natural_exact (Nat.le_trans lt small))
      (ih _ small fun j h => each j (Nat.le_trans (Nat.le_succ i) h))

theorem sequence (test : Nat → Bool) (ok : Nat → Prop) (i n : Nat)
    (small : i+n ≤ 2^53) (eq : ∀ j, test j = true ↔ ok j) :
    checks test i n = true ↔ Steps ok (i+n) i := by
  rw [checks_iff]
  exact ⟨fun run => Steps.complete ok i n small (fun j a b => (eq j).mp (run j a b)),
    fun run j a b => (eq j).mpr (run.bounds.2 j a b)⟩

theorem inclusive_test {stop i : Nat} (bound : stop+1 ≤ 2^53) (hi : i ≤ stop+1) :
    (Number.ofNat i).le (.ofNat stop) = (Number.ofNat i).lt (.ofNat (stop+1)) := by
  rw [Number.natural_le (Nat.le_trans hi bound) (Nat.le_trans (Nat.le_succ _) bound),
      Number.natural_lt (Nat.le_trans hi bound) bound]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,decide_eq_true_eq]; exact Nat.lt_succ_iff.symm)

end JsProof.Test262.NumericSpaces
