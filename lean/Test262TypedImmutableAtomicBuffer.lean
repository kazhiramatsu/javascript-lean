import Test262TypedImmutableAtomicGate

/-!
The primitive factory argument n leads to a zero-filled ArrayBuffer of n times the lane width. Transfer detaches the old storage and protects the fresh storage. The new view has offset zero and element count n, for every lane and both endian choices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableAtomic
open Values (Text Number)
open Objects (Heap ObjectId)
open Objects.TypedArrays (Element Witness Slots)
open Objects.TypedArrays.Immutable (Access World Transferred)
open GeneratorMeta (V unpack repack guarded)
open Assignments (ascii)
open AtomicAccess (Request Fault Location)
open TypedArrayFamily (Family Features Visits)

open Objects.TypedArrays.Immutable (Fresh transfer transferred)
open TypedImmutableGate (full initial slots fits length)
open Objects.DataViews (zeros)
open Objects.TypedArrays (accepted_iff)

def setup (e : Element) (n : Nat) : World :=
  transfer (initial e n zeros) (full e n 0) (full e n 1)

structure Ready (e : Element) (n : Nat) (w : World) : Prop where
  moved : Transferred (initial e n zeros) w (full e n 0) (full e n 1) n
  detached : w.load 0 = .detached
  extent : w.load 2 = .live (n*e.bytes)
  locked : w.locked 2 = true
  clean : ∀ i < n*e.bytes, w.bytes 2 i = 0
  valid : Objects.TypedArrays.validate (slots e n) w.load (.object 3) = .normal (full e n 1)
  length : (full e n 1).length = some n
  reads : ∀ le i, i < n →
    (Objects.TypedArrays.Transfer.lane (full e n 1).view le i).read w.bytes = 0

theorem prepared (e : Element) (n : Nat) : Ready e n (setup e n) := by
  have ok : Fresh (initial e n zeros) (full e n 0) (full e n 1) n :=
    ⟨rfl,rfl,show (0 : Nat) ≠ 2 by decide,rfl,length ..,length ..,rfl,rfl,rfl,rfl,rfl⟩
  have done := transferred ok
  refine ⟨done,done.sourceGone,done.extent,done.immutable,?_,
    accepted_iff.mpr ⟨3,_,_,rfl,rfl,done.extent,fits e _ 1,rfl⟩,length ..,?_⟩
  · intro i lt
    apply done.byte
    rw [Objects.TypedArrays.Witness.byteLength,ok.original]
    exact lt
  · intro le i lt
    exact (done.lane le lt).trans (Objects.DataViews.pack_zero (fun _ => rfl) _ _ _)

theorem Ready.denied {S A : Type} (built : Ready e n w)
    (write : mode op = .write) (request : Request S) (resume : Location → S → Except Fault A × S)
    (s : S) :
    invoke op (slots e n) w (.object 3) request resume s = (.error .typeError,s) :=
  (TypedImmutableAtomic.locked (slots := slots e n) (receiver := .object 3) (w := w)
    (v := (full e n 1).view) (i := 3) write rfl built.locked request resume s).2

theorem byte_count (e : Element) :
    8 * e.bytes < 2^53 ∧ 8 * e.bytes ≤ 64 := by
  cases e <;> decide

end JsProof.Test262.TypedImmutableAtomic
