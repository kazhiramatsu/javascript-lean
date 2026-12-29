import Test262MathSumResult

/-!
Consume the next iterator outcome before applying the range guard to a value. A nonnumber closes with TypeError even after NaN. An abrupt IteratorStepValue propagates directly. A normal end performs the single final rounding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSum
open JsProof.Values
open Binary64 (units infinity signedCode)

def limit := 2^53 - 1

inductive Failure where
  | type | range | abrupt
  deriving Repr

inductive Next where
  | number (n : Number)
  | other
  | endOfInput
  | abrupt

inductive Transition where
  | advance (count : Nat) (state : State)
  | complete (value : Number)
  | propagate (error : Failure)
  | close (pending : Failure)

def step (k : Nat) (a : State) : Next → Transition
  | .endOfInput => .complete (finish a)
  | .abrupt => .propagate .abrupt
  | .number x => if k < limit then .advance (k+1) (combine a (part x)) else .close .range
  | .other => if k < limit then .close .type else .close .range

theorem invalid (room : k < limit) (a : State) : step k a .other = .close .type := by
  rw [step,ite_eq_left room]

theorem full (enough : limit ≤ k) (a : State) (x : Number) :
    step k a (.number x) = .close .range ∧ step k a .other = .close .range := by
  rw [step,step,ite_eq_right (Nat.not_lt_of_ge enough),ite_eq_right (Nat.not_lt_of_ge enough)]
  exact ⟨rfl,rfl⟩

theorem consume (room : k < limit) (a : State) (x : Number) :
    step k a (.number x) = .advance (k+1) (combine a (part x)) := by
  rw [step,ite_eq_left room]

inductive Fold : Nat → State → List Number → Nat → State → Prop
  | nil : Fold k a [] k a
  | cons : Classified x (part x) →
      step k a (.number x) = .advance (k+1) (combine a (part x)) →
      Fold (k+1) (combine a (part x)) xs n b → Fold k a (x::xs) n b

theorem reached (size : k+xs.length ≤ limit) (a : State) :
    Fold k a xs (k+xs.length) (combine a (total xs)) := by
  induction xs generalizing k a with
  | nil =>
    rw [total,combine_right]
    exact .nil
  | cons x xs ih =>
    have low := Nat.succ_le_succ (Nat.le_add_right k xs.length)
    rw [List.length_cons,Nat.add_succ] at size
    have room : k < limit := Nat.le_trans low size
    rw [total,← combine_assoc,List.length_cons,Nat.add_succ,← Nat.succ_add]
    exact .cons (classify x) (consume room _ _) (ih (by rw [Nat.succ_add]; exact size) _)

theorem Fold.endpoints (got : Fold k a xs n b) :
    k+xs.length ≤ limit ∨ xs = [] := by
  induction got with
  | nil => exact .inr rfl
  | @cons x k a xs n b _ op _ ih =>
    left
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add]
    cases ih with
    | inl yes => exact yes
    | inr empty =>
      subst xs
      by_cases room : k < limit
      · exact room
      · rw [step,ite_eq_right room] at op
        cases op

theorem Fold.outcome (got : Fold k a xs n b) :
    n = k+xs.length ∧ b = combine a (total xs) := by
  induction got with
  | nil => exact ⟨rfl,(combine_right _).symm⟩
  | cons _ _ _ ih =>
    rw [List.length_cons,Nat.add_succ,← Nat.succ_add,total,← combine_assoc]
    exact ih

theorem fold_iff (init : k ≤ limit) :
    Fold k a xs n b ↔ k+xs.length ≤ limit ∧ n = k+xs.length ∧ b = combine a (total xs) := by
  constructor
  · intro h
    refine ⟨?_,h.outcome⟩
    cases h.endpoints with
    | inl size => exact size
    | inr empty => subst xs; exact init
  · rintro ⟨size,rfl,rfl⟩
    exact reached size a

structure Summed (xs : List Number) (v : Number) : Prop where
  count : xs.length ≤ limit
  calls : Fold 0 .minusZero xs xs.length (total xs)
  done : step xs.length (total xs) .endOfInput = .complete v
  rounded : Rounded (total xs) v

theorem folded (xs : List Number) (bound : xs.length ≤ limit) :
    Fold 0 .minusZero xs xs.length (total xs) := by
  have got := reached (k:=0) (xs:=xs) (by rw [Nat.zero_add]; exact bound) .minusZero
  rw [Nat.zero_add,combine_left] at got
  exact got

theorem summed_iff : Summed xs y ↔ xs.length ≤ limit ∧ sum xs = y := by
  constructor
  · intro h
    exact ⟨h.count,finish_iff.mpr h.rounded⟩
  · rintro ⟨bound,rfl⟩
    exact ⟨bound,folded xs bound,rfl,finish_iff.mp rfl⟩

theorem Summed.permute (ok : Summed xs y) (order : List.Perm xs ys) : Summed ys y :=
  summed_iff.mpr ⟨order.length_eq ▸ ok.count,(MathSum.permute order).symm.trans (summed_iff.mp ok).2⟩

end JsProof.Test262.MathSum
