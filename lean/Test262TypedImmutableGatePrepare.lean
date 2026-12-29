import Test262TypedImmutableGateConvert

/-!
The immutable factory takes an initialized typed array, transfers
its buffer and constructs a full-length view of the new fixed block.
Physical storage and canonical indexed observations agree, including
for zero length. The two allocations use distinct slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access Method)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open ForOf.Resize (scalar conversion)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot Filled)
open DataViews (Bytes zeros)

def full (e : Element) (n b : Nat) : Witness :=
  ⟨2*b+1,⟨e,2*b,0,some n⟩,.live (n*e.bytes)⟩

theorem fits (e : Element) (n b : Nat) : (full e n b).view.Fits (n*e.bytes) := by
  apply (TypedArrays.fixed_iff (count:=n) rfl).mpr
  change 0+n*e.bytes ≤ n*e.bytes
  rw [Nat.zero_add]
  exact Nat.le_refl _

theorem length (e : Element) (n b : Nat) : (full e n b).length = some n :=
  TypedArrays.live_length (fits e n b)

def slots (e : Element) (n : Nat) : TypedArrays.Slots := fun i =>
  if i = 3 then some (full e n 1).view else if i = 1 then some (full e n 0).view else none

def initial (e : Element) (n : Nat) (mem : Bytes) : World :=
  ⟨mem,fun b => if b = 0 then .live (n*e.bytes) else .detached,fun _ => false⟩

structure Built (e : Element) (le : Bool) (xs : Column) (b : Nat) (mem : Bytes) : Prop where
  writes : Filled (full e xs.length b) le 0 xs zeros mem
  indexed : TypedSpan.Indexed (full e xs.length b) le mem xs

structure Prepared (e : Element) (le : Bool) (xs : Column) (w : World) : Prop where
  data : ∃ h, Built e le xs 0 h ∧ Transferred (initial e xs.length h) w
    (full e xs.length 0) (full e xs.length 1) xs.length
  protectedBytes : w.locked 2 = true
  valid : TypedArrays.validate (slots e xs.length) w.load (.object 3) = .normal (full e xs.length 1)
  indexed : TypedSpan.Indexed (full e xs.length 1) le w.bytes xs

variable {e : Element} {xs : Column} {le : Bool} {h : Bytes}

theorem build (exact : xs.all (TypedArrayIndex.exactCell e) = true)
    (small : xs.length ≤ 10) (le : Bool) (b : Nat) : ∃ h, Built e le xs b h := by
  obtain ⟨mem,writes⟩ := TypedArrayIndex.fill (w:=full e xs.length b) exact le 0 zeros
  refine ⟨mem,writes,TypedSpan.indexed (length e _ _) small ?_⟩
  intro i v hit
  have read := writes.read hit
  rw [Nat.zero_add] at read
  exact read

theorem prepare (built : Built e le xs 0 h) (small : xs.length ≤ 10) :
    ∃ w, Prepared e le xs w := by
  let n := xs.length
  have ok : TypedArrays.Immutable.Fresh (initial e n h) (full e n 0) (full e n 1) n :=
    ⟨rfl,rfl,show (0 : Nat) ≠ 2 by decide,rfl,length ..,length ..,rfl,rfl,rfl,rfl,rfl⟩
  have moved := TypedArrays.Immutable.transferred ok
  refine ⟨_,⟨h,built,moved⟩,moved.immutable,TypedArrays.accepted_iff.mpr
    ⟨3,_,_,rfl,rfl,moved.extent,fits e _ 1,rfl⟩,TypedSpan.indexed (length e _ _) small ?_⟩
  intro i v hit
  have read := built.writes.read hit
  rw [Nat.zero_add] at read
  have step := moved.lane le (TypedArrayIndex.in_range.mp ⟨_,hit⟩)
  exact (congrArg (format e).decode step).trans read
end JsProof.Test262.TypedImmutableGate
