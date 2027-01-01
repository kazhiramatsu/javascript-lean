import JSourceCopyReceipt

/-! The common part of the three semantics stops at getting the
    descriptors. Scalar conversion, storage and byte-level readback
    are claims of the pinned typed-array model only. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Objects Values
open JsProof.Test262
open Objects.TypedArrays.Transfer
open TypedSetPrimitive (Task Memory)
open TypedArrayFamily (Family)
open TypedArrayStates (targetId)
open ArraySearch (truncate toLength)
open Assign (lengthKey indexKey)

open TypedSetPrimitive (ops)
variable {k : Family} {a : Task} {str : Text} {d : StringCopy.Plan}
  {z h t : Memory} {o : Object} {i index len : Nat}

open TypedSetPrimitive (OutcomeOf Executes)
variable {cfg : Concrete.Input} {cx : Typed.E .t_execution_ctx}
  {start : Nat} {seen : Text} {xs : ByteConversions.Column}

variable (r : StringCopy.Receipt cfg cx k a str seen d o start z xs)
include r

theorem StringCopy.Receipt.length :
    StringBox.Common cfg cx (StringBox.domain r.view.box).valid StringBox.name_valid
      (StringBox.length str) ∧
    Get (ops k a.before.length).calls d.boxed d.src lengthKey (.object d.src) d.boxed.nodes.length
      (.normal (.primitive (.number (Number.ofNat seen.length))),d.boxed) := by
  rw [r.count]
  exact ⟨r.view.length,StringCopy.length_get r.view.box _⟩

theorem StringCopy.Receipt.unit (j : Nat) (hit : j < seen.length) :
    StringBox.Common cfg cx (StringBox.domain r.view.box).valid (NumberInput.valid j)
      (StringIndex.data seen[j]) ∧
    StringCopy.Change k a.before.length start d.src j seen[j]
      (seen.drop (j+1)).length d.boxed z := by
  have change := r.events.change r.begins.live j hit
  rw [Nat.zero_add] at change
  refine ⟨?_,change⟩
  have small := r.begins.size r.checked.1
  have eq := r.same
  subst seen
  exact (r.view.characters j hit).mpr (Nat.lt_of_lt_of_le hit (Nat.le_trans small (by decide)))

theorem StringCopy.Receipt.bytes
    {flags : TypedArrayFamily.Features} {half : Bool}
    {e : TypedArrays.Element} {f : TypedArrayFamily.Factory}
    (factory : f ∈ TypedArraySetup.factories .mutable flags)
    (kind : e ∈ k.elements half) (little : Bool) :
    ∃ log, TypedSetStore.Applied (TypedStaticStore.record a.before.length e f) little
      a.before z.extra.edits log ∧
      TypedSetStore.Readable (TypedStaticStore.record a.before.length e f) little xs log :=
  r.result.readable factory kind little

theorem StringCopy.Receipt.image_exact (ys : ByteConversions.Column)
    (other : Executes k a (.cells ys)) : ys = xs := by
  have run : Executes k a (.cells xs) := ⟨_,r.result⟩
  exact TypedSetPrimitive.Result.cells.inj (other.unique run)

theorem StringCopy.Receipt.unique {other : Text} {d' : StringCopy.Plan}
    {o' : Object} {offset' : Nat} {z' : Memory} {ys : ByteConversions.Column}
    (more : StringCopy.Receipt cfg cx k a str other d' o' offset' z' ys) :
    seen = other ∧ z = z' ∧ xs = ys := by
  have final := r.result.machine.unique more.result.machine
  exact ⟨r.same.trans more.same.symm,congrArg End.heap final,
    TypedSetPrimitive.Result.cells.inj (r.claimed.symm.trans more.claimed)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringCopy.Receipt.length
#print axioms JsProof.JSCert.Source.StringCopy.Receipt.unit
#print axioms JsProof.JSCert.Source.StringCopy.Receipt.bytes
#print axioms JsProof.JSCert.Source.StringCopy.Receipt.image_exact
#print axioms JsProof.JSCert.Source.StringCopy.Receipt.unique
