import ObjectDataViewRules

/-! ECMA-262 (2025) §25.3.2.1 steps 1–9. ToIndex(byteOffset)
runs before the first length snapshot. An explicit byteLength may
change the buffer, but its first check still uses this snapshot.
No prototype read or object allocation occurs here. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.DataViews.Construction
open TypedArrays

structure Input (S : Type) where
  newTarget : Bool
  buffer : Option ObjectId
  fixed : Bool
  offset : Conversion S Nat
  count : Option (Conversion S Nat)
  observe : S → Observe

inductive Fault where
  | missingTarget | brand | offset (reason : Error) | detachedBefore
  | initialOffset | length (reason : Error) | initialLength
  | prototype (reason : Error) | detachedAfter | finalOffset | finalLength
  deriving Repr, DecidableEq, Lean.ToExpr

def Fault.error : Fault → Error
  | .missingTarget | .brand | .detachedBefore | .detachedAfter => .typeError
  | .initialOffset | .initialLength | .finalOffset | .finalLength => .rangeError
  | .offset e | .length e | .prototype e => e

structure Candidate where
  slot : Slot
  initial : Nat
  explicit : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Result (S α : Type) := Except Fault α × S
abbrev Initial (S : Type) := Result S Candidate

def implicitLength (fixed : Bool) (size start : Nat) :=
  if fixed then some (size - start) else none

def extent (input : Input S) (buf start size : Nat) (s : S) : Initial S :=
  match input.count with
  | none =>
    (.ok ⟨⟨buf,start,implicitLength input.fixed size start⟩,size,false⟩,s)
  | some convert =>
    match convert s with
    | (.error e,t) => (.error (.length e),t)
    | (.ok n,t) =>
      if start + n ≤ size then (.ok ⟨⟨buf,start,some n⟩,size,true⟩,t)
      else (.error .initialLength,t)

def beginView (input : Input S) (s : S) : Initial S :=
  if input.newTarget then
    match input.buffer with
    | none => (.error .brand,s)
    | some id =>
      match input.offset s with
      | (.error e,t) => (.error (.offset e),t)
      | (.ok start,t) =>
        match input.observe t id with
        | .detached => (.error .detachedBefore,t)
        | .live size =>
          if start ≤ size then extent input id start size t
          else (.error .initialOffset,t)
  else (.error .missingTarget,s)

inductive Extent (input : Input S) (buf start size : Nat) (s : S) : Initial S → Prop where
  | omitted : input.count = none → Extent input buf start size s
      (.ok ⟨⟨buf,start,implicitLength input.fixed size start⟩,size,false⟩,s)
  | abrupt : input.count = some convert → convert s = (.error e,t) →
      Extent input buf start size s (.error (.length e),t)
  | excess : input.count = some convert → convert s = (.ok n,t) → size < start + n →
      Extent input buf start size s (.error .initialLength,t)
  | supplied : input.count = some convert → convert s = (.ok n,t) → start + n ≤ size →
      Extent input buf start size s (.ok ⟨⟨buf,start,some n⟩,size,true⟩,t)

inductive Begins (input : Input S) (s : S) : Initial S → Prop where
  | absent : input.newTarget = false → Begins input s (.error .missingTarget,s)
  | unbranded : input.newTarget = true → input.buffer = none → Begins input s (.error .brand,s)
  | abrupt : input.newTarget = true → input.buffer = some buf → input.offset s = (.error e,t) →
      Begins input s (.error (.offset e),t)
  | detached : input.newTarget = true → input.buffer = some buf → input.offset s = (.ok start,t) →
      input.observe t buf = .detached → Begins input s (.error .detachedBefore,t)
  | excess : input.newTarget = true → input.buffer = some buf → input.offset s = (.ok start,t) →
      input.observe t buf = .live size → size < start → Begins input s (.error .initialOffset,t)
  | checked : input.newTarget = true → input.buffer = some buf → input.offset s = (.ok start,t) →
      input.observe t buf = .live size → start ≤ size → Extent input buf start size t out →
      Begins input s out

variable {input : Input S} {s t : S} {out : Initial S} {buf start size : Nat}

theorem extent_iff : extent input buf start size s = out ↔ Extent input buf start size s out := by
  constructor
  · rintro rfl
    rw [extent]
    cases key : input.count with
    | none => exact .omitted key
    | some f =>
      dsimp only
      cases value : f s with
      | mk r t =>
        cases r with
        | error e => exact .abrupt key value
        | ok n =>
          dsimp only
          by_cases h : start + n ≤ size
          · rw [ite_eq_left h];exact .supplied key value h
          · rw [ite_eq_right h];exact .excess key value (Nat.lt_of_not_ge h)
  · intro run
    rw [extent]
    cases run with
    | omitted key => rw [key]
    | abrupt key value => rw [key];dsimp only;rw [value]
    | supplied key value h => rw [key];dsimp only;rw [value];dsimp only;rw [ite_eq_left h]
    | excess key value h => rw [key];dsimp only;rw [value];dsimp only;rw [ite_eq_right (Nat.not_le_of_gt h)]

theorem begins_iff : beginView input s = out ↔ Begins input s out := by
  constructor
  · rintro rfl
    rw [beginView]
    cases key : input.newTarget with
    | false => exact .absent key
    | true =>
      rw [ite_eq_left rfl]
      cases b : input.buffer with
      | none => exact .unbranded key b
      | some id =>
        dsimp only
        cases i : input.offset s with
        | mk r t =>
          cases r with
          | error e => exact .abrupt key b i
          | ok n =>
            dsimp only
            cases live : input.observe t id with
            | detached => exact .detached key b i live
            | live size =>
              dsimp only
              by_cases h : n ≤ size
              · rw [ite_eq_left h]
                exact .checked key b i live h (extent_iff.mp rfl)
              · rw [ite_eq_right h];exact .excess key b i live (Nat.lt_of_not_ge h)
  · intro run
    rw [beginView]
    cases run with
    | absent key => rw [key];rfl
    | unbranded key b => rw [ite_eq_left key,b]
    | abrupt key b i => rw [ite_eq_left key,b];dsimp only;rw [i]
    | detached key b i live => rw [ite_eq_left key,b];dsimp only;rw [i];dsimp only;rw [live]
    | excess key b i live h =>
      rw [ite_eq_left key,b];dsimp only;rw [i];dsimp only;rw [live];dsimp only
      rw [ite_eq_right (Nat.not_le_of_gt h)]
    | checked key b i live h a =>
      rw [ite_eq_left key,b];dsimp only;rw [i];dsimp only;rw [live];dsimp only
      rw [ite_eq_left h,extent_iff.mpr a]

theorem Begins.snapshot {plan : Candidate} (run : Begins input s (.ok plan,t)) :
    ∃ before, input.offset s = (.ok plan.slot.offset,before) ∧
      input.observe before plan.slot.buffer = .live plan.initial ∧
      plan.slot.offset ≤ plan.initial ∧
      plan.slot.offset + plan.slot.fixed.getD 0 ≤ plan.initial := by
  cases run with
  | checked _ _ i live h a =>
    cases a with
    | supplied _ _ small => exact ⟨_,i,live,h,small⟩
    | omitted _ =>
      refine ⟨_,i,live,h,?_⟩
      rw [implicitLength]
      cases input.fixed with
      | false => exact h
      | true => exact Nat.le_of_eq (Nat.add_sub_of_le h)

end JsProof.Objects.DataViews.Construction
