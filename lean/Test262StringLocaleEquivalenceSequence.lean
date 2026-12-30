import Test262StringLocaleEquivalenceRealm
import Test262UriBitsArithmetic

/-! A sequence of wrapper assignments carries the original str1
identity through all declarations of str2. The literal array loop reads
the row at the current numeric index, checks both columns in order, and
increments the counter as a binary64 Number. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringLocaleEquivalence
open Objects
open Values (Text Number)
open StringScripts (World)
open Strings.Collation (Collator)
open StringCalls (ops)

abbrev Rows := List (Text × Text)
abbrev Checks := List (Text × Nat)

inductive Program where
  | iterate (rows : Rows) (expected : Nat)
  | wrappers (left : Text) (checks : Checks)
  deriving Repr, Lean.ToExpr, DecidableEq

def visit (r : Objects.Value) : Checks → World → Bool
  | [],_ => true
  | (y,n) :: more,h =>
    if n = 0 then
      match boxed y h with
      | some (a,u) =>
        match issue r a u with
        | some t => visit r more t
        | none => false
      | none => false
    else false

inductive Visited (r : Objects.Value) : Checks → World → World → Prop where
  | done : Visited r [] h h
  | step : boxed y h = some (a,u) → Passed u r a t → Visited r more t z →
      Visited r ((y,0) :: more) h z

theorem visits (ok : visit r checks h = true) : ∃ z, Visited r checks h z := by
  induction checks generalizing h with
  | nil => exact ⟨h,.done⟩
  | cons row more ih =>
    obtain ⟨y,n⟩ := row
    rw [visit] at ok
    split at ok
    next isZero =>
      subst n
      split at ok
      next a u openBox =>
        split at ok
        next t hit =>
          obtain ⟨z,tail⟩ := ih ok
          exact ⟨z,.step openBox (issued hit) tail⟩
        next => cases ok
      next => cases ok
    next => cases ok

inductive Loop (rows : Rows) : Nat → Nat → Prop where
  | stop : (Number.ofNat i).lt (.ofNat rows.length) = false → Loop rows i i
  | next : (Number.ofNat i).lt (.ofNat rows.length) = true →
      rows.drop i = (x,y) :: more → Passed initial (literal x) (literal y) initial →
      Compound.ArithmeticNumber.run (.ofNat i) (.ofNat 1) .add = some (.ofNat (i+1)) →
      Loop rows (i+1) j → Loop rows i j

private theorem shift {rows : Rows} {i : Nat} :
    rows.drop (i+1) = (rows.drop i).tail := by
  induction i generalizing rows with
  | zero => cases rows <;> rfl
  | succ k ih =>
    cases rows with
    | nil => rfl
    | cons _ xs => exact ih (rows := xs)

private theorem walk {rows rest : Rows} {i : Nat}
    (max : rows.length ≤ 2^53) (atRow : rows.drop i = rest)
    (length : i + rest.length = rows.length)
    (ok : rest.all (fun row => accepted row.1 row.2) = true) : Loop rows i rows.length := by
  induction rest generalizing i with
  | nil =>
    change i + 0 = rows.length at length
    rw [Nat.add_zero] at length
    rw [length]
    exact .stop (by rw [Number.natural_lt max max,decide_eq_false (Nat.lt_irrefl _)])
  | cons row rest ih =>
    obtain ⟨x,y⟩ := row
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    have len : (i+1) + rest.length = rows.length := by
      rw [Nat.add_assoc,Nat.add_comm 1]; exact length
    have lt : i < rows.length := by rw [← len];exact Nat.le_add_right _ _
    have inc := UriBits.add (x := i) (y := 1) (Nat.le_trans lt max)
    exact .next (by rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt lt) max) max,
      decide_eq_true lt]) atRow (accepted_pair first) inc
      (ih (by rw [shift,atRow];rfl) len last)

def check : Program → Bool
  | .iterate rows n => decide (rows.length ≤ 4294967295) && decide (n = 0) &&
      rows.all (fun row => accepted row.1 row.2)
  | .wrappers x checks =>
    match boxed x initial with
    | some (r,h) => visit r checks h
    | none => false

def Verified (p : Program) : Prop := Listed ∧ match p with
  | .iterate rows n => rows.length ≤ 4294967295 ∧ n = 0 ∧ Loop rows 0 rows.length
  | .wrappers x checks => ∃ r h z, boxed x initial = some (r,h) ∧ Visited r checks h z

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨listed,?_⟩
  cases p with
  | iterate rows n =>
    obtain ⟨args,hit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨size,target⟩ := Bool.and_eq_true_iff.mp args
    have limit := of_decide_eq_true size
    exact ⟨limit,of_decide_eq_true target,walk (Nat.le_trans limit (by decide))
      rfl (Nat.zero_add rows.length) hit⟩
  | wrappers x checks =>
    rw [check] at ok
    split at ok
    next r h alloc =>
      obtain ⟨z,done⟩ := visits ok
      exact ⟨r,h,z,alloc,done⟩
    next => cases ok

end JsProof.Test262.StringLocaleEquivalence
