import Test262ForOfRead
import Test262TypedArrayConversionField

/-!
Fixed live unshared Number typed arrays. The source checker uses
the shared conversion algorithm to verify exact preservation of every
admitted input and update. TypedArraySetElement and the corresponding
get are represented by SetRead at the actual index. Either byte order
is allowed, held fixed for the whole execution.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Typed
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Fixed SetRead)
open ByteConversions (Field)
open TypedArrayConversion (element signature)
open TypedArrayInstances (initial)

def datum (x : Nat) : Values.Datum := .number (.ofNat x)

def supported (f : Field) (x : Nat) : Bool :=
  decide (x < 128) && ByteConversions.row f (datum x) (datum x)

def converted (f : Field) (n : Nat) : Objects.Value :=
  ByteConversions.input f (.ofNat n)

def array (f : Field) (count : Nat) : Fixed :=
  ⟨(initial.withBuffer (element f) count).next,initial.next,element f,count⟩

theorem allocation (f : Field) (n : Nat) :
    TypedArrayInstances.Created (element f) n initial :=
  TypedArrayInstances.allocate _ _ (Nat.le_of_eq TypedArrayInstances.initial_next.symm)

theorem live (f : Field) (n : Nat) :
    let store := initial.withArray (element f) n
    let view := array f n
    Objects.TypedArrays.validate store.slots store.load (.object view.id) =
      .normal view.record ∧ view.record.length = some n :=
  ⟨(allocation f n).witness,(array f n).length⟩

def Writes (a : Fixed) (f : Field) (little : Bool) (i x : Nat) (h k : Bytes) :=
  SetRead a f.format little i (converted f x) (.primitive (datum x)) h k

variable {a : Fixed} {f : Field} {little : Bool} {i j x : Nat} {h k : Bytes}

theorem write_exists (kind : a.kind = element f) (ok : supported f x = true)
    (index : i < a.count) (little : Bool) (h : Bytes) :
    ∃ k, Writes a f little i x h k := by
  rw [supported,Bool.and_eq_true] at ok
  obtain ⟨number,source,word,nan,encoded,decoded⟩ := ByteConversions.row_iff.mp ok.2
  change some (Values.Number.ofNat x) = some number at source
  cases source
  have size : f.format.width = a.kind.bytes := by
    rw [kind]
    exact (signature f).2.2.1
  exact a.setRead little size index encoded decoded h

theorem apart (a : Fixed) (little : Bool) (neq : i ≠ j) :
    (a.span little i).Apart (a.span little j) := by
  rcases Nat.lt_or_gt_of_ne neq with left | right
  · apply Or.inr
    apply Or.inl
    change i * a.kind.bytes + a.kind.bytes ≤ j * a.kind.bytes
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ left
  · apply Or.inr
    apply Or.inr
    change j * a.kind.bytes + a.kind.bytes ≤ i * a.kind.bytes
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ right

theorem Writes.distinct (s : Writes a f little i x h k) (neq : i ≠ j) :
    a.get f.format little j k = a.get f.format little j h := by
  obtain ⟨_,_,_,stored,_⟩ := s.effect
  have same := stored.framed (apart a little neq)
  rw [Objects.TypedArrays.Fixed.get,Objects.TypedArrays.Fixed.get,same]

theorem Writes.exact (s : Writes a f little i x h k) :
    a.get f.format little i k = .primitive (datum x) ∧
    (∀ j, i ≠ j → a.get f.format little j k = a.get f.format little j h) ∧
    (∀ buffer pos, buffer ≠ a.buffer → k buffer pos = h buffer pos) := by
  refine ⟨s.observed,fun _ neq => s.distinct neq,?_⟩
  exact fun _ _ different => s.outside (.inl different)

end JsProof.Test262.ForOf.Typed
