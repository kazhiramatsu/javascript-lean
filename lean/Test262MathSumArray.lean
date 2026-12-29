import Test262MathSumSteps
import ObjectArrayLiteralIterator

/-!
Connect a fresh dense array to the summation fold. Every successful IteratorStepValue has a done read followed by a value read before the numerical update. A final done result triggers rounding without another value read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathSum
open JsProof.Values
open Binary64 (units infinity signedCode)

open JsProof.Objects
open Iteration.Indexed
open IteratorResult (doneKey valueKey)

def box (x : Number) : Objects.Value := .primitive (.number x)

variable {S : Type}

inductive Consume (p : Layout) : World S → Nat → State → List Number → World S → Number → Prop
  | done : Step (plain p) w (j,z) → read z.heap j doneKey = some (.primitive (.flag true)) →
      step k a .endOfInput = .complete y → Rounded a y → Consume p w k a [] z y
  | next {t : World S} : Step (plain p) w (j,t) →
      read t.heap j doneKey = some (.primitive (.flag false)) →
      read t.heap j valueKey = some (box x) → Classified x (part x) →
      step k a (.number x) = .advance (k+1) (combine a (part x)) →
      Consume p t (k+1) (combine a (part x)) xs z y → Consume p w k a (x::xs) z y

variable {p : Layout} {w z : World S}

theorem consume_array (steps : Fold k a xs n b)
    (calls : Collected (plain p) w (xs.map box) z) (rounded : Rounded b y) :
    Consume p w k a xs z y := by
  induction steps generalizing w with
  | nil =>
    cases calls with
    | stop advance end_ => exact .done advance end_ (congrArg _ (finish_iff.mpr rounded)) rounded
  | cons mark transfer _ ih =>
    cases calls with
    | more advance live read rest => exact .next advance live read mark transfer (ih rest rounded)

theorem Consume.returns (trace : Consume p w k a xs z y) : y = finish (combine a (total xs)) := by
  induction trace with
  | done _ _ _ near => rw [total,combine_right]; exact (finish_iff.mpr near).symm
  | next _ _ _ _ _ _ ih => rw [total,← combine_assoc]; exact ih

def array (xs : List Number) := ArrayJoin.Dense.array id (xs.map box)

theorem Summed.literal (h : Summed xs y) (small : xs.length ≤ Arrays.maxLength)
    (p : Layout) (heap : Heap S) :
    let fresh := heap.allocate (array xs)
    heap.node fresh.1 = none ∧ ∃ z,
      Consume p (start fresh.2 fresh.1 .value) 0 .minusZero xs z y ∧
      z.heap.node fresh.1 = some (array xs) ∧ z.cursor.source = none := by
  have size : (xs.map box).length ≤ Arrays.maxLength := by rw [List.length_map];exact small
  obtain ⟨z,calls,kept,done⟩ := Literal.dense p (heap.node_allocate (array xs)) size
  exact ⟨heap.allocate_fresh _,z,consume_array h.calls calls h.rounded,kept,done⟩

end JsProof.Test262.MathSum
