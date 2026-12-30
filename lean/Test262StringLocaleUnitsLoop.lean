import Test262StringLocaleUnitsCall

/-! Scope the host observations to the actual call indices. The
four comparisons in the iteration do not share a Collator object.
The counter evolves by the binary64 addition operation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringLocaleUnits
open Objects
open Values (Text Number)
open StringLocaleEquivalence (initial literal Listed listed site to_text)
open Strings.Collation (Collator)
open Strings.Collation.Scale
open StringCalls (ops)

abbrev Rows := List Text

inductive Program where
  | iterate (xs : Rows)
  | reverse (x y : Text) (inequality : Bool)
  deriving Lean.ToExpr, Repr

def Repeated (stream : Stream) (i : Nat) : Rows → Prop
  | [] => True
  | x :: more => Stable stream (4*i) x ∧ Repeated stream (i+1) more

inductive Loop (stream : Stream) (rows : Rows) : Nat → Nat → Prop where
  | stop : (Number.ofNat i).lt (.ofNat rows.length) = false → Loop stream rows i i
  | next : (Number.ofNat i).lt (.ofNat rows.length) = true →
      rows.drop i = x :: more → Row stream (4*i) x →
      Compound.ArithmeticNumber.run (.ofNat i) (.ofNat 1) .add = some (.ofNat (i+1)) →
      Loop stream rows (i+1) j → Loop stream rows i j

private theorem shift {rows : Rows} {i : Nat} :
    rows.drop (i+1) = (rows.drop i).tail := by
  induction i generalizing rows with
  | zero => cases rows <;> rfl
  | succ k ih =>
    cases rows with
    | nil => rfl
    | cons _ xs => exact ih (rows := xs)

private theorem walk {stream : Stream} {rows rest : Rows} {i : Nat}
    (max : rows.length ≤ 2^53) (atRow : rows.drop i = rest)
    (length : i + rest.length = rows.length)
    (ok : rest.all Strings.allowed = true) (host : Repeated stream i rest) : Loop stream rows i rows.length := by
  induction rest generalizing i with
  | nil =>
    change i + 0 = rows.length at length
    rw [Nat.add_zero] at length
    rw [length]
    exact .stop (by rw [Number.natural_lt max max,decide_eq_false (Nat.lt_irrefl _)])
  | cons x rest ih =>
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
    have len : (i+1) + rest.length = rows.length := by
      rw [Nat.add_assoc,Nat.add_comm 1]; exact length
    have lt : i < rows.length := by rw [← len];exact Nat.le_add_right _ _
    have inc := UriBits.add (x := i) (y := 1) (Nat.le_trans lt max)
    exact .next (by rw [Number.natural_lt (Nat.le_trans (Nat.le_of_lt lt) max) max,
      decide_eq_true lt]) atRow (row first host.1) inc
      (ih (by rw [shift,atRow];rfl) len last host.2)

def check : Program → Bool
  | .iterate rows => decide (rows.length ≤ 4294967295) && rows.all Strings.allowed
  | .reverse x y inequality => (Strings.allowed x && Strings.allowed y) && inequality

def Verified (p : Program) : Prop := Listed ∧ match p with
  | .iterate rows => rows.length ≤ 4294967295 ∧
      ∀ stream, Repeated stream 0 rows → Loop stream rows 0 rows.length
  | .reverse x y inequality => inequality = true ∧
      ∀ stream, Paired stream x y → Reverse stream x y

theorem verified {p : Program} (ok : check p = true) : Verified p := by
  refine ⟨listed,?_⟩
  cases p with
  | iterate rows =>
    obtain ⟨size,hit⟩ := Bool.and_eq_true_iff.mp ok
    have limit := of_decide_eq_true size
    exact ⟨limit,fun _ => walk (Nat.le_trans limit (by decide)) rfl (Nat.zero_add _) hit⟩
  | reverse x y inequality =>
    obtain ⟨inputs,test⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp inputs
    exact ⟨test,fun _ => reverse a b⟩

end JsProof.Test262.StringLocaleUnits
