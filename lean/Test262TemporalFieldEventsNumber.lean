import Test262TemporalBagEvents
import Test262TemporalDefaultFields
import ObjectTemporalIncrement

/-!
Temporal truncates after JavaScript has rounded the decimal literal
to binary64. Recover a finite magnitude before dividing by the scale
of the least subnormal. A nonpositive day or month cannot pass.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)

def number : Scalar → Option Int
  | .integer z => if z.natAbs ≤ 2^53 then some z else none
  | .tenth c x =>
    if c < 10^20 ∧ Decimal.ofRatio false c 10 = some x then Increment.truncate x else none
  | _ => none

inductive Truncated : Scalar → Int → Prop where
  | integral {z} : (Literal.integer z).Exact → Truncated (.integer z) z
  | rounded {c x neg size} : c < 10^20 → Decimal.Rounded false c 10 x →
      x.finiteUnits = some (neg,size) → Truncated (.tenth c x) (Increment.whole neg size)

theorem truncated {a z} (h : number a = some z) : Truncated a z := by
  cases a <;> try cases h
  case integer x =>
    rw [number] at h
    split at h
    · rename_i good
      cases h
      exact .integral (Literal.exact_value (x := .integer z) (decide_eq_true good))
    · cases h
  case tenth c x =>
    rw [number] at h
    split at h
    · rename_i good
      cases hit : x.finiteUnits with
      | none => rw [Increment.truncate,hit] at h; cases h
      | some p =>
        obtain ⟨neg,size⟩ := p
        rw [Increment.truncate,hit] at h
        cases h
        exact .rounded good.1 ((Decimal.ofRatio_iff ..).mp good.2) hit
    · cases h

def part (b : Bag) (k : Part) := b.fetch (ascii k.name)

def numeric (b : Bag) : List Part → Option TemporalTypes.Bag
  | [] => some []
  | k::ks => do
    let z ← number (part b k)
    guard (decide (TemporalTypes.convert k (some (.int z)) = some .proceed))
    let tail ← numeric b ks
    return (k,.int z)::tail

inductive Converted (b : Bag) : List Part → TemporalTypes.Bag → Prop where
  | nil : Converted b [] []
  | more {k ks z xs} : Truncated (part b k) z →
      TemporalTypes.convert k (some (.int z)) = some .proceed → Converted b ks xs →
      Converted b (k::ks) ((k,.int z)::xs)

theorem converted {b ks xs} (h : numeric b ks = some xs) : Converted b ks xs := by
  induction ks generalizing xs with
  | nil => cases h; exact .nil
  | cons k ks ih =>
    rw [numeric] at h
    obtain ⟨z,conv,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨_,valid,h⟩ := Assign.bind_some_iff.mp h
    obtain ⟨ys,tail,h⟩ := Assign.bind_some_iff.mp h
    cases h
    exact .more (truncated conv) (of_decide_eq_true (GeneratorMeta.guarded valid)) (ih tail)

end JsProof.Test262.TemporalFieldEvents
