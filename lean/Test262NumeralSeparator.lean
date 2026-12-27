import Test262NumericTextRules

/-!
ECMA-262 (2025) §12.9.3. Numeric separators may occur only between
two digits in the same radix. In decimal notation a dot, exponent marker
or sign therefore starts a new run. The prefixes are handled separately.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Numeral
open Values

def digitAt (base u : Nat) : Bool := (NumericText.digit base u).isSome

def between (base : Nat) (left : Bool) (rest : Text) : Bool :=
  left && rest.head?.any (digitAt base)

def strip (base : Nat) : Bool → Text → Option Text
  | _, [] => some []
  | left, u :: rest =>
    if u = 95 then
      if between base left rest then strip base false rest else none
    else (strip base (digitAt base u) rest).map (u :: ·)

/-- A derivation records both neighbours of every removed character.
The start of a digit run has no left neighbour. -/
inductive Spelling (base : Nat) : Bool → Text → Text → Prop where
  | nil (left) : Spelling base left [] []
  | keep {left u rest out} (other : u ≠ 95)
      (tail : Spelling base (digitAt base u) rest out) :
      Spelling base left (u :: rest) (u :: out)
  | skip {u rest out} (digit : digitAt base u = true)
      (tail : Spelling base false (u :: rest) out) :
      Spelling base true (95 :: u :: rest) out

variable {base u : Nat} {left : Bool} {s t : Text}

theorem Spelling.result (h : Spelling base left s t) : strip base left s = some t := by
  induction h with
  | nil => rfl
  | keep other _ ih => rw [strip,ite_eq_right other,ih]; rfl
  | @skip u rest _ digit _ ih =>
    rw [strip,ite_eq_left rfl,ite_eq_left (show between base true (u :: rest) = true from digit),ih]

theorem spelling (h : strip base left s = some t) : Spelling base left s t := by
  induction s generalizing left t with
  | nil =>
    cases h
    exact .nil _
  | cons u rest ih =>
    rw [strip] at h
    split at h
    next sep =>
      subst u
      split at h
      next pair =>
        cases left with
        | false => cases pair
        | true =>
          cases rest with
          | nil => cases pair
          | cons v vs => exact .skip pair (ih h)
      next => cases h
    next other =>
      cases tail : strip base (digitAt base u) rest with
      | none => rw [tail] at h; cases h
      | some out =>
        rw [tail] at h
        cases h
        exact .keep other (ih tail)

theorem strip_iff : strip base left s = some t ↔ Spelling base left s t :=
  ⟨spelling,Spelling.result⟩

def erase : Text → Text
  | [] => []
  | u :: rest => if u = 95 then erase rest else u :: erase rest

theorem Spelling.erases (h : Spelling base left s t) : erase s = t := by
  induction h with
  | nil => rfl
  | keep other _ ih => rw [erase,ite_eq_right other,ih]
  | skip _ _ ih => exact ih

theorem Spelling.unique {r : Text} (a : Spelling base left s t) (b : Spelling base left s r) :
    t = r := a.erases.symm.trans b.erases

theorem leading : strip base false (95 :: s) = none := by
  rw [strip,ite_eq_left rfl]; rfl

theorem trailing : strip base left [95] = none := by
  cases left <;> rfl

theorem adjacent : strip base left (95 :: 95 :: s) = none := by
  rw [strip,ite_eq_left rfl]
  split
  · exact leading
  · rfl

end JsProof.Test262.Numeral
