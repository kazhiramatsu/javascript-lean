import Test262AtomicViewsIndices

/-!
Atomics.isLockFree with fixed one- and two-byte agent fields and an explicit edition boundary at eight bytes. Every combination of the fields is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicLockFree
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number)
open AtomicAccess (Read)
open Objects.TypedArrays (Element)
open Objects.ArraySearch (Offset truncate)

/-- A fresh 8-byte observation is indexed by query position under the weaker
16th-edition guarantee. The 17th edition uses position zero at every query. -/
inductive Field where
  | one | two | eight (position : Nat)
  deriving Repr, DecidableEq

abbrev Agent := Field → Bool

inductive Answer where
  | fixed (b : Bool)
  | field (f : Field)
  deriving Repr, DecidableEq

def Answer.atAgent (a : Agent) : Answer → Bool
  | .fixed b => b
  | .field k => a k

def lookup (stable : Bool) (pos : Nat) : Offset → Answer
  | .natural 1 => .field .one
  | .natural 2 => .field .two
  | .natural 4 => .fixed true
  | .natural 8 => .field (.eight (if stable then 0 else pos))
  | _ => .fixed false

def answer (stable : Bool) (pos : Nat) (n : Number) :=
  lookup stable pos (truncate n)

theorem Answer.complete {x y : Answer} :
    x = y ↔ ∀ a : Agent, x.atAgent a = y.atAgent a := by
  constructor
  · intro same a; rw [same]
  · intro all
    cases x with
    | fixed b =>
      cases y with
      | fixed c => exact congrArg Answer.fixed (all (fun _ => false))
      | field k =>
        have clash : b = !b := all (fun _ => !b)
        cases b <;> cases clash
    | field j =>
      cases y with
      | fixed b =>
        have clash : (!b) = b := all (fun _ => !b)
        cases b <;> cases clash
      | field k =>
        have hit : decide (j=j) = decide (k=j) := all (fun f => decide (f=j))
        exact congrArg Answer.field (of_decide_eq_true (hit.symm.trans (decide_eq_true rfl))).symm

theorem answer_same (h : truncate m = truncate n) :
    answer stable pos m = answer stable pos n := congrArg (lookup stable pos) h

theorem same_size (a : Agent) (x : Number) (i j : Nat) :
    (answer true i x).atAgent a = (answer true j x).atAgent a := by
  unfold answer
  generalize truncate x = width
  cases width with
  | natural n =>
    match n with
    | 0|1|2|3|4|5|6|7|8|_+9 => rfl
  | _ => rfl

theorem size4 (a : Agent) (i : Nat) :
    (answer stable i (.ofNat 4)).atAgent a = true := rfl

theorem size8 (a : Agent) (i : Nat) : (answer true i (.ofNat 8)).atAgent a = a (.eight 0) := rfl

theorem changed8 :
    ∃ a : Agent, (answer false 0 (.ofNat 8)).atAgent a ≠ (answer false 1 (.ofNat 8)).atAgent a :=
  ⟨fun f => decide (f = .eight 0), by intro h; cases h⟩

theorem supported (w : Offset) (a : Agent)
    (away : w ≠ .natural 1 ∧ w ≠ .natural 2 ∧ w ≠ .natural 4 ∧ w ≠ .natural 8) :
    (lookup stable pos w).atAgent a = false := by
  cases w with
  | natural n =>
    match n with
    | 1 => exact False.elim (away.1 rfl)
    | 2 => exact False.elim (away.2.1 rfl)
    | 4 => exact False.elim (away.2.2.1 rfl)
    | 8 => exact False.elim (away.2.2.2 rfl)
    | 0|3|5|6|7|_+9 => rfl
  | _ => rfl

end JsProof.Test262.AtomicLockFree
