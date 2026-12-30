import Test262TemporalMonthPriorityCall
import Test262CompoundNumbers
import NumberOrder

/-!
Model the computed and clamped numeric month in month-day callbacks. Use the JS slice operation, numeric conversion, binary64 arithmetic and the two short-circuit comparisons. Check the exact output before storing it.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthPriority
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalTypes (Part Fault Global TypeErrorInfo Clean Bag Atom Stored)
open TemporalInvalid (Realm Site)
open TemporalFieldOrder (Access scan reads)
open FieldOrder (parseCode Code)
open TemporalISOResolution (Context site keys shape supported Trial initial witness)
open TemporalFieldOrder (Prepared prepares prepared)
open IntrinsicOwn (Reads)
open Assign (lengthKey indexKey)
variable {S : Type} {w t u v z : World S} {r : Realm} {e : TypeErrorInfo}
  {f : Family} {a i j fn n : Nat} {strict : Bool} {xs : Bag} {s : Text} {fault : Fault}

open JsProof.Test262.Compound.ArithmeticNumber (sum)

def slice (s : Text) := Strings.Segment.slice.answer s (.natural 1) (some (.natural 3))

def fromCode (s : Text) : Option Number := do
  let x ← NumericText.toNumber (slice s)
  let offset ← sum (.ofNat s.length) (.ofInt (-3))
  sum x offset

def derived (s : Text) : Option Nat := do
  guard (3 ≤ s.length ∧ s.length ≤ 4)
  let (n,[]) ← ISO.two (slice s) | none
  let m := n + (s.length-3)
  guard (fromCode s = some (.ofNat m) ∧ m ≤ 100)
  return m

structure Derived (s : Text) (m : Nat) : Prop where
  digits : ∃ n, ISO.Digits 2 0 (slice s) n [] ∧ m = n + (s.length-3)
  actual : ∃ x offset, NumericText.toNumber (slice s) = some x ∧
    sum (.ofNat s.length) (.ofInt (-3)) = some offset ∧ sum x offset = some (.ofNat m)
  small : m ≤ 100

theorem derived_ok {m : Nat} (h : derived s = some m) : Derived s m := by
  unfold derived at h
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp h
  obtain ⟨⟨n,tail⟩,eq,h⟩ := Assign.bind_some_iff.mp rest
  cases tail with
  | cons _ _ => cases h
  | nil =>
    obtain ⟨_,good,fin⟩ := Assign.bind_some_iff.mp h
    unfold guard at good
    split at good
    · next valid =>
      cases fin
      refine ⟨⟨n,ISO.digits_iff.mp eq,rfl⟩,?_,valid.2⟩
      have got := valid.1
      unfold fromCode at got
      obtain ⟨x,hx,rest⟩ := Assign.bind_some_iff.mp got
      obtain ⟨y,hy,add⟩ := Assign.bind_some_iff.mp rest
      exact ⟨x,y,hx,hy,add⟩
    · cases good

def clamped (n : Nat) : Option Nat := do
  if ← (Number.ofNat n).lessThan (.ofNat 1) then return 1
  if ← (Number.ofNat 12).lessThan (.ofNat n) then return 12
  return n

inductive Clamped (n : Nat) : Nat → Prop where
  | low : (Number.ofNat n).lessThan (.ofNat 1) = some true → Clamped n 1
  | high : (Number.ofNat n).lessThan (.ofNat 1) = some false →
      (Number.ofNat 12).lessThan (.ofNat n) = some true → Clamped n 12
  | keep : (Number.ofNat n).lessThan (.ofNat 1) = some false →
      (Number.ofNat 12).lessThan (.ofNat n) = some false → Clamped n n

theorem clamped_ok {m : Nat} (ok : clamped n = some m) : Clamped n m := by
  unfold clamped at ok
  obtain ⟨a,lo,h⟩ := Assign.bind_some_iff.mp ok
  cases a with
  | true => cases h; exact .low lo
  | false =>
    obtain ⟨b,hi,h⟩ := Assign.bind_some_iff.mp h
    cases b with
    | true => cases h; exact .high lo hi
    | false => cases h; exact .keep lo hi

end JsProof.Test262.TemporalMonthPriority
