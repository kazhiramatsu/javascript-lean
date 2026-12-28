import Test262IteratorBufferImage

/-!
Refine a compact decoded column to in-bounds typed lookups on a
fixed, live buffer. There is no trace of user code in these lookups.
Every read goes through the integer-indexed data descriptor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)
open TypedArrays (Fixed Element)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell)
open DataViews (Bytes zeros)
set_option exponentiation.threshold 4096

def slots (a : Fixed) : TypedArrays.Slots :=
  fun i => if i = a.id then some a.view else none

def observeSize (a : Fixed) : TypedArrays.Observe :=
  fun i => if i = a.buffer then .live a.size else .detached

theorem validated (a : Fixed) :
    TypedArrays.validate (slots a) (observeSize a) (.object a.id) = .normal a.record :=
  a.validated (by rw [slots,ite_eq_left rfl]) (by rw [observeSize,ite_eq_left rfl])

def length (a : Fixed) (w : Level) (i : ObjectId) : Option (Nat × Level) := do
  guard (decide (i = a.id))
  return (← (TypedArrays.witness (observeSize a) i a.view).length,w)

theorem length_iff {a w i out} : length a w i = some out ↔
    i = a.id ∧ out = (a.count,w) := by
  have equal : TypedArrays.witness (observeSize a) a.id a.view = a.record := by
    change TypedArrays.Witness.mk _ _ (observeSize a a.buffer) = _
    rw [observeSize,ite_eq_left rfl];rfl
  constructor
  · intro ok
    obtain ⟨_,id,more⟩ := unpack ok
    have eq := of_decide_eq_true (guarded id)
    subst i
    rw [equal,a.length] at more
    exact ⟨rfl,(Option.some.inj more).symm⟩
  · rintro ⟨rfl,rfl⟩
    unfold length
    rw [equal,a.length]
    exact repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl

def compact (a : Fixed) (ys : Column) : Engine where
  proto := layout
  length := length a
  element w i n := do
    guard (decide (i = a.id ∧ n < a.count ∧ n ≤ 2^53))
    return (.primitive (← atIndex ys n),w)

def access (a : Fixed) (little : Bool) (last : Bytes) (i : ObjectId) (n : Nat) : Option V := do
  guard (decide (i = a.id))
  let .data v true true true ← (Snapshot.mk a.record little last).descriptor (.ofNat n) | none
  return v

def physical (a : Fixed) (little : Bool) (last : Bytes) : Engine where
  proto := layout
  length := length a
  element w i n := (access a little last i n).map (·,w)

theorem valid {a : Fixed} {i : Nat} (before : i < a.count) (small : i ≤ 2^53) :
    TypedArrayIndex.Valid a.record (.ofNat i) i := by
  refine ⟨?_,?_,a.count,a.length,before⟩
  · rw [NumberOps.Exact,NumberOps.numerator,Number.natural_exact small]
    rfl
  · intro eq
    have exact := Number.natural_exact small
    rw [eq] at exact
    cases exact

theorem Writes.descriptor {a : Fixed} {little xs ys h last i value}
    (ok : Writes a little 0 xs ys h last) (before : i < a.count) (small : i ≤ 2^53)
    (got : atIndex ys i = some value) :
    (Snapshot.mk a.record little last).descriptor (.ofNat i) =
      some (.fresh (.primitive value)) := by
  refine TypedArrayIndex.descriptor_iff.mpr ⟨i,valid before small,?_⟩
  have read := ok.read got
  rw [Nat.zero_add] at read
  have same : (Snapshot.mk a.record little last).span i = a.span little i := by
    change DataViews.Span.mk a.buffer (0 + i * a.kind.bytes) _ _ = _
    rw [Nat.zero_add];rfl
  rw [Snapshot.value,same]
  change Descriptor.fresh _ = Descriptor.fresh ((TypedArrayResize.format a.kind).decode _)
  rw [read]

theorem Writes.refines {a : Fixed} {little xs ys h last}
    (ok : Writes a little 0 xs ys h last) :
    Indexed.Refines (compact a ys) (physical a little last) := by
  refine ⟨rfl,fun hit => hit,?_⟩
  intro w i n t hit
  obtain ⟨_,witness,rest⟩ := unpack hit
  obtain ⟨id,before,small⟩ := of_decide_eq_true (guarded witness)
  subst i
  obtain ⟨_,got,eq⟩ := unpack rest
  cases eq
  dsimp only [physical]
  rw [access,decide_eq_true rfl,ok.descriptor before small got]
  rfl
end JsProof.Test262.IteratorBuffer
