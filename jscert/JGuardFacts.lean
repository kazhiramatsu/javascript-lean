import JFunctions

/-! Discriminators for the execution relation. The pinned relational
constructors remain available separately. Inspect the represented value
before taking a branch. In particular a fault is never a negative answer
to a type test. Symbols and BigInts are outside the ES5 fragment. -/

set_option backward.match.sparseCases false

namespace JsProof.JSCert.Typed.Execution
open Concrete Values Objects

namespace Guard

/-- ES5.1 §15.2.3.5 step 1. Both branches reject unrecognised values. -/
def prototype : T → Option Bool
  | .val (.object _) | .val (.primitive .null) => some true
  | .val (.primitive .undef) | .val (.primitive (.flag _))
  | .val (.primitive (.text _)) | .val (.primitive (.number _)) => some false
  | _ => none

/-- ES5.1 §15.3.4.3 steps 2–3. Null and undefined take the empty-list
branch. Every object proceeds to reading length, regardless of identity. -/
def badArgArray : T → Bool
  | .val (.primitive (.flag _)) | .val (.primitive (.text _))
  | .val (.primitive (.number _)) => true
  | _ => false

/-- ES5.1 §15.4.2.2. A single numeric argument is never an item. -/
def singleItem : T → Bool
  | .val (.object _) | .val (.primitive .undef) | .val (.primitive .null)
  | .val (.primitive (.flag _)) | .val (.primitive (.text _)) => true
  | _ => false

/-- §§15.4.2.2 and 15.4.5.1. Check the previously computed Uint32 against
the Number, without collapsing the two evaluations in ArraySetLength.
Signed zeros are equal here. A malformed Uint32 is not a RangeError. -/
def lengthMatch : T → T → Option Bool
  | .z n, .val (.primitive (.number x)) =>
      if 0 ≤ n ∧ n ≤ 4294967295 then some ((Number.ofInt n).strictEqual x) else none
  | _, _ => none

/-- The source uses ToInt32 in place of ToInteger. Limit both leaf
rules to nonnegative, unwrapped indices and the actual UTF-16 length.
A negative intermediate index must never select the first code unit. -/
def stringWindow : T → T → T → Bool
  | .val (.primitive (.text s)), .z i, .z len =>
      decide (0 ≤ i ∧ i < 2147483648 ∧ len = Int.ofNat s.length)
  | _, _, _ => false

/-- §8.12.9 steps 8–9. A generic update cannot change property kind. -/
def changesKind : T → T → Bool
  | .attr (.data ..), .fields d => d.valid && d.accessor
  | .attr (.accessor ..), .fields d => d.valid && d.data
  | _, _ => false

theorem prototype_iff (v : T) :
    prototype v = some true ↔ v = nullV ∨ ∃ i, v = loc i := by
  cases v with
  | val v =>
    cases v with
    | primitive d => cases d <;> simp [prototype, nullV, loc]
    | _ => simp [prototype, nullV, loc]
  | _ => simp [prototype, nullV, loc]

theorem badArgArray_iff (v : T) : badArgArray v = true ↔
    (∃ b, v = flag b) ∨ (∃ u, v = units u) ∨ (∃ n, v = num n) := by
  cases v with
  | val v =>
    cases v with
    | primitive d => cases d <;> simp [badArgArray, flag, units, num]
    | _ => simp [badArgArray, flag, units, num]
  | _ => simp [badArgArray, flag, units, num]

theorem singleItem_not_number (v : T) (ok : singleItem v = true) (x : Number) :
    v ≠ num x := by
  intro eq
  rw [eq] at ok
  contradiction

theorem lengthMatch_iff (i : Int) (n : Number) :
    lengthMatch (.z i) (num n) = some true ↔
      (0 ≤ i ∧ i ≤ 4294967295) ∧ (Number.ofInt i).strictEqual n = true := by
  by_cases h : 0 ≤ i ∧ i ≤ 4294967295 <;> simp [num, lengthMatch, h]

theorem generic_preserves_kind (a : Descriptor) (d : Properties.Fields)
    (data : d.data = false) (accessor : d.accessor = false) :
    changesKind (.attr a) (.fields d) = false := by
  cases a <;> simp only [changesKind, data, accessor, Bool.and_false]

end Guard
end JsProof.JSCert.Typed.Execution
