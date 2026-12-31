import Test262SmTypedShadowHeap
import Test262SmTypedPoisonBufferTrap

/-!
SetTypedArrayFromTypedArray takes the source length from its witness. Model the real ToIntegerOrInfinity offset, disconnected stores and raw byte transfer. The ordinary read exposes the fake length even if it would fail the range check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShadow
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot Classified fetch)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSet (config live built)
open SmTypedSeries (view cell)
open SmTypedDense (blank)
open TypedSetGate.Id (typedSrc)
open IteratorObjects (nextKey)
open Objects.Iteration

open DataViews (zeros)
open TypedArrays.Transfer (rawCopy lane)

structure Copy where
  count : Nat
  mask : Mask
  capacity : Nat
  offset : Nat
  deriving Lean.ToExpr

def src (c : Copy) := TypedSetCopy.fresh c.count .uint8 .passthrough
def dst (c : Copy) := view .uint8 c.capacity
def result (c : Copy) := rawCopy (src c) (dst c) c.offset zeros

def checkCopy (c : Copy) := decide (c.offset + c.count ≤ c.capacity ∧ c.capacity ≤ 4096)

structure Copied (c : Copy) : Prop where
  limit : c.capacity ≤ 4096
  source : SmTypedSet.Built .uint8 c.count
  destination : SmTypedSet.Built .uint8 c.capacity
  descriptor : Defined c.mask typedSrc (donor c.mask)
  ordinary : ∀ le, fetch (inspect c.count typedSrc) ⟨src c,le,zeros⟩ (donor c.mask)
    slot (.object typedSrc) 1 = some (c.mask.out,donor c.mask)
  both : TypedSetCopy.Pair (src c) (dst c) c.count c.capacity
  transfer : TypedSetCopy.EqualKind (src c) (dst c) (num c.offset) c.offset
    c.count c.capacity zeros (result c)

theorem copy_iff : checkCopy c = true ↔ Copied c := by
  rw [checkCopy,decide_eq_true_eq]
  constructor
  · rintro ⟨room,small⟩
    have size := Nat.le_trans room small
    have input := Nat.le_trans (Nat.le_add_left c.count c.offset) size
    have offset := Nat.le_trans (Nat.le_add_right c.offset c.count) size
    have paired : TypedSetCopy.Pair (src c) (dst c) c.count c.capacity :=
      TypedSetCopy.apart (k:=.uint8) (e:=.uint8) (f:=.passthrough) (g:=.passthrough) input small
    exact ⟨small,built _ input,built _ small,secondary _,fun _ => (secondary _).read _ rfl _,
      paired,TypedSetCopy.equalKind paired rfl room
        (d:=.ofNat c.offset) rfl (ArraySearch.trunc_nat (Nat.le_trans offset (by decide))) _⟩
  · intro ok; exact ⟨ok.transfer.exact.room,ok.limit⟩

theorem Copied.image (ok : Copied c) (le : Bool) :
    (∀ i, i < c.count → (lane (dst c).view le (c.offset+i)).read (result c) = 0) ∧
    (∀ i, i < c.offset ∨ c.offset+c.count ≤ i →
      (lane (dst c).view le i).read (result c) = 0) ∧
    (∀ i, result c (src c).view.buffer i = zeros (src c).view.buffer i) := by
  have exact := ok.transfer.exact
  exact ⟨fun _ h => (exact.lane le h).trans (SmTypedDense.zero_read _),
    fun _ h => (exact.stable le h).trans (SmTypedDense.zero_read _),
    exact.separate (show (src c).view.buffer ≠ (dst c).view.buffer by
      change TypedSetGate.secondary ≠ bufferId
      decide)⟩

theorem Copied.tooLarge (ok : Copied c) (fake : c.mask = .data n)
    (large : c.capacity < c.offset+n) :
    c.offset+c.count ≤ c.capacity ∧ ¬(c.offset+n ≤ c.capacity) ∧
    ∀ le, fetch (inspect c.count typedSrc) ⟨src c,le,zeros⟩ (donor c.mask)
      slot (.object typedSrc) 1 = some (.normal (num n),donor c.mask) := by
  refine ⟨ok.transfer.exact.room,Nat.not_le.mpr large,?_⟩
  intro le
  rw [ok.ordinary,fake]
  rfl

end JsProof.Test262.SmTypedShadow
