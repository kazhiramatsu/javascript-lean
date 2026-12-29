import ObjectDateNumericWrite

/-!
A last, supplied operand equal to NaN or either infinity invalidates
an initially valid Date. This statement retains the actual binary64
arguments through the conversion boundary and covers all setters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Dates.NonFinite
open Values (Number)

inductive Bad where
  | nan | positive | negative
  deriving Repr, Lean.ToExpr

def Bad.number : Bad → Number
  | .nan => .nan
  | .positive => .posInfinity
  | .negative => .negInfinity

def args (xs : List Nat) (b : Bad) : List Value :=
  xs.map (fun x => (Epoch.finite (Int.ofNat x)).value) ++ [.primitive (.number b.number)]

def epochs (xs : List Nat) : List Epoch :=
  xs.map (fun x => .finite (Int.ofNat x)) ++ [.invalid]

def fits (m : Method) (xs : List Nat) : Bool :=
  m.setter && m.listed && xs.all (fun x => decide (x ≤ 2^53)) &&
    decide (xs.length + 1 ≤ m.arity)

variable {S : Type} {w : World S} {i : ObjectId} {m : Method}
  {xs : List Nat} {n : Int} {p : Parts}

theorem converted (w : World S) (b : Bad)
    (safe : xs.all (fun x => decide (x ≤ 2^53)) = true) :
    Converts numeric (args xs b) w (.normal (epochs xs)) w := by
  induction xs with
  | nil =>
    exact .more (by cases b <;> rfl) .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at safe
    exact .more (numeric_exact (x := .finite (Int.ofNat x)) safe.1 w) (ih safe.2)

theorem last_invalid (xs : List Nat) : integers (epochs xs) = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (integers (epochs xs)).map _ = none
    rw [ih]; rfl

theorem change_invalid {f : Field} (parts : decompose n = some p)
    (inside : xs.length + 1 ≤ f.arity) :
    change f n (epochs xs) = some (.store .invalid) := by
  have length : (epochs xs).length = xs.length + 1 := by
    rw [epochs,List.length_append,List.length_map]; rfl
  have nonempty : (epochs xs).isEmpty = false := by cases xs <;> rfl
  unfold change
  rw [nonempty,length,decide_eq_true inside,parts,last_invalid]; rfl

theorem stored (parts : decompose n = some p) (enabled : m.setter = true)
    (listed : m.listed = true) (inside : xs.length + 1 ≤ m.arity) :
    edit m (.finite n) (epochs xs) = some (.store .invalid) := by
  cases m with
  | set u f =>
    have done : change f n (epochs xs) = some (.store .invalid) :=
      change_invalid parts inside
    cases f <;> first | exact done | cases listed
  | setTime =>
    have empty := List.length_eq_zero_iff.mp
      (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (show xs.length+1 ≤ 1 from inside)))
    rw [empty]; rfl
  | _ => cases enabled

theorem updated (b : Bad) (slot : w.internal i = some (.finite n))
    (parts : decompose n = some p) (ok : fits m xs = true) :
    Update m numeric w i (args xs b) (.normal .invalid) (w.put i .invalid) := by
  rw [fits,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨enabled,listed⟩,safe⟩,inside⟩ := ok
  have positive : m.arity ≠ 0 := Nat.ne_of_gt
    (Nat.lt_of_lt_of_le (Nat.succ_pos _) inside)
  refine .normal slot positive ?_ (stored parts enabled listed inside)
  have nonempty : (args xs b).isEmpty = false := by cases xs <;> rfl
  have length : (args xs b).length ≤ m.arity := by
    rw [args,List.length_append,List.length_map]; exact inside
  rw [supplied,nonempty,ite_eq_right (by decide : ¬ false = true),List.take_of_length_le length]
  exact converted w b safe

end JsProof.Objects.Dates.NonFinite
