import Test262IteratorLocateSyntax
import Test262TryIntegerFloor
import Test262CompoundNumbers
import Test262IteratorCellsCompare
import Test262NumberText
import Test262Reflexivity

/-!
Bound each specialization to the small integer domain and derive
its result from the ordinary arithmetic and Number::toString models.
The repeated writer consumes indices 0 through 7 at most. A positive
search literal or data cell is at most 10, including the two-digit
boundary. BigInt rendering uses base-ten digits without a suffix.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorLocate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory Plan initial emitted)
open IteratorStable (Setup Rule Write Mutation Action Engine)
open ArraySearch (Method)
open KeyedTable.Read (take text word datum Reader)
open IteratorResize.Read (nat name)
open Assign (lengthKey indexKey)

set_option exponentiation.threshold 4096
set_option maxHeartbeats 1200000

open JsProof.Test262.Compound.ArithmeticNumber (quotient)
open IteratorCells (everyIndex everyIndex_ok)

def half (i : Nat) : Option Number :=
  (quotient (.ofNat i) (.ofNat 2)).bind TryInteger.floor

theorem floor_check :
    everyIndex (fun k => decide (half k = some (.ofNat (k / 2)))) 8 = true := by
  kernel_rfl

theorem first_eight {k : Nat} (valid : k < 8) :
    ∃ x, quotient (.ofNat k) (.ofNat 2) = some x ∧ TryInteger.Floor x (.ofNat (k / 2)) := by
  have ok := of_decide_eq_true (everyIndex_ok floor_check k valid)
  obtain ⟨x,divide,rounded⟩ := unpack ok
  exact ⟨x,divide,TryInteger.floor_sound rounded⟩

def compact (x : Number) : Option Text := do
  let .natural n := ArraySearch.truncate x | none
  guard (decide (n < 11 ∧ x = .ofNat n))
  return NumberText.digits n

theorem digits_check :
    everyIndex (fun k => decide (NumberText.render (.ofNat k) = some (NumberText.digits k))) 11 =
      true := by kernel_rfl

theorem spelling {x : Number} {s : Text} (ok : compact x = some s) :
    NumberText.render x = some s := by
  rw [compact] at ok
  cases pos : ArraySearch.truncate x <;> rw [pos] at ok <;> try cases ok
  next n =>
    obtain ⟨_,hit,done⟩ := unpack ok
    obtain ⟨bound,rfl⟩ := of_decide_eq_true (guarded hit)
    cases done
    exact of_decide_eq_true (everyIndex_ok digits_check n bound)

def render : V → Option Text
  | .primitive (.number x) => compact x
  | .primitive (.big (.ofNat n)) => some (NumberText.digits n)
  | _ => none

theorem fromNumber {x : Number} {s : Text} (ok : render (.primitive (.number x)) = some s) :
    NumberText.spelling x = s ∧ NumericText.toNumber s = some (NumberText.canonical x) :=
  NumberText.render_iff.mp (spelling ok)

theorem fromBigInt (n : Nat) :
    render (.primitive (.big (.ofNat n))) = some (NumberText.digits n) := rfl
end JsProof.Test262.IteratorLocate
