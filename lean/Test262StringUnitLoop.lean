import ValueModel
import Test262Assert
import NumberOrder

/-! A loop over arbitrary-length ECMAScript strings. The guard and the
counter are Numbers. Each successful iteration reads one own UTF-16
code unit, including either half of an astral character. Comparing the
lengths and completing all iterations characterizes text equality. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringUnitLoop
open Values

def Measured (x y : Text) :=
  (Datum.text x).read (.length false) = (Datum.number (.ofNat x.length)).out ∧
  (Datum.text y).read (.length false) = (Datum.number (.ofNat y.length)).out ∧
  Harness.strict (.number (.ofNat x.length)) (.number (.ofNat y.length)) = true

def Checked (x y : Text) (i : Nat) :=
  ∃ u, (Datum.text x).read (.unit false i) = (Datum.text [u]).out ∧
    (Datum.text y).read (.unit false i) = (Datum.text [u]).out ∧
    Harness.strict (.text [u]) (.text [u]) = true

inductive Iterations (x y : Text) : Nat → Prop where
  | done : (Number.ofNat i).lt (.ofNat y.length) = false → Iterations x y i
  | step : (Number.ofNat i).lt (.ofNat y.length) = true → Checked x y i →
      (Number.ofNat (i+1)).finiteUnits = some (false,(i+1)*2^1074) →
      Iterations x y (i+1) → Iterations x y i

variable {x y : Text} {i j : Nat}

theorem length_exact (sx : x.length ≤ 2^53) (sy : y.length ≤ 2^53) (read : Measured x y) :
    x.length = y.length := by
  have same := (Number.strict_int_iff (a:=.ofNat x.length) (b:=.ofNat y.length) sx sy).mp
    read.2.2
  exact Int.ofNat.inj same

theorem indexed (inside : i < x.length) :
    (Datum.text x).read (.unit false i) = (Datum.text [x[i]]).out := by
  rw [Datum.read,Text.atUnit_get inside]

theorem Checked.equal (ok : Checked x y i) (a : i < x.length) (b : i < y.length) :
    x[i] = y[i] := by
  obtain ⟨u,left,right,_⟩ := ok
  have eq := left.trans right.symm
  rw [indexed a,indexed b,Datum.out,Datum.out] at eq
  injection eq with d _ _
  injection d with text
  exact (List.cons.inj text).1

theorem Iterations.checks (ok : Iterations x y i) (safe : y.length ≤ 2^53)
    (lo : i ≤ j) (hi : j < y.length) : Checked x y j := by
  induction ok with
  | @done n stop =>
    have before := Nat.lt_of_le_of_lt lo hi
    rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt before) safe) safe,
      decide_eq_true before] at stop
    cases stop
  | @step n _ hit _ _ ih =>
    cases Nat.eq_or_lt_of_le lo with
    | inl eq => cases eq;exact hit
    | inr lt => exact ih lt

theorem units_equal (size : x.length = y.length)
    (each : ∀ k, ∀ a : k < x.length, ∀ b : k < y.length, x[k] = y[k]) : x = y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons => cases size
  | cons c cs ih =>
    cases y with
    | nil => cases size
    | cons d ds =>
      have eq : c = d := each 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      have tail := ih (y:=ds) (Nat.succ.inj size)
        (fun k a b => each (k+1) (Nat.succ_lt_succ a) (Nat.succ_lt_succ b))
      rw [eq,tail]

theorem iterations (safe : x.length ≤ 2^53) (remaining : Nat)
    (offset : i + remaining = x.length) : Iterations x x i := by
  induction remaining generalizing i with
  | zero =>
    have same : i = x.length := offset
    rw [same]
    apply Iterations.done
    rw [Number.natural_lt safe safe,decide_eq_false_iff_not.mpr (Nat.lt_irrefl _)]
  | succ k ih =>
    have size : i < x.length := by
      rw [← offset]
      exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)
    have bound : i+1 ≤ 2^53 := Nat.le_trans size safe
    refine .step ?_ ⟨x[i],indexed size,indexed size,decide_eq_true rfl⟩
      (Number.natural_exact bound) (ih ?_)
    · rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt size) safe) safe,decide_eq_true size]
    · rw [Nat.succ_add];exact offset

theorem loop_iff (sx : x.length ≤ 2^53) (sy : y.length ≤ 2^53) :
    Measured x y ∧ Iterations x y 0 ↔ x = y := by
  constructor
  · rintro ⟨len,loop⟩
    exact units_equal (length_exact sx sy len) (fun k a b =>
      (loop.checks sy (Nat.zero_le k) b).equal a b)
  · intro eq
    subst y
    exact ⟨⟨rfl,rfl,(Number.strictEqual_self _).mpr (Number.natural_not_nan _)⟩,
      iterations sx x.length (Nat.zero_add _)⟩

end JsProof.Test262.StringUnitLoop
