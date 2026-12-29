import Test262TypedImmutableGatePrepare
import Test262AtomicAccessIndices
import Test262AtomicNotifyQueue

/-!
TC39 Immutable ArrayBuffers proposal, ValidateIntegerTypedArray and ValidateAtomicAccessOnIntegerTypedArray. Only private buffers cross this gate. Argument expressions are evaluated before entry. The conversion of the supplied index, further arguments and the operation itself are continuations.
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

open Objects.TypedArrays.Immutable (check read_agrees write_agrees write_locked)

def mode : AtomicAccess.Op → Access
  | .load | .notify | .wait | .waitAsync => .read
  | _ => .write

def target (a : Access) (slots : Slots) (w : World) (receiver : V) : AtomicAccess.Target :=
  match (check slots w.load w.locked a receiver).completion with
  | some (.normal view) => ⟨some view,false⟩
  | _ => ⟨none,false⟩

variable {S A : Type} {op : AtomicAccess.Op} {slots : Slots} {w : World} {receiver : V}

def invoke (op : AtomicAccess.Op) (slots : Slots) (w : World) (receiver : V) (index : Request S)
    (next : Location → S → Except Fault A × S) (s : S) :=
  AtomicAccess.invoke op (target (mode op) slots w receiver) index next s

theorem locked (write : mode op = .write)
    (slot : Objects.TypedArrays.read slots receiver = some (i,v))
    (closed : w.locked v.buffer = true) (index : Request S)
    (next : Location → S → Except Fault A × S) (s : S) :
    check slots w.load w.locked (mode op) receiver = .denied .immutable ∧
    invoke op slots w receiver index next s = (.error .typeError,s) := by
  have blocked := write_locked slot closed w.load
  refine ⟨write.symm ▸ blocked,?_⟩
  rw [invoke,write,target,blocked]
  rfl

theorem unchanged (slot : Objects.TypedArrays.read slots receiver = some (i,v))
    (openForWrite : w.locked v.buffer = false) :
    target .write slots w receiver = target .read slots w receiver := by
  rw [target,target,write_agrees slot openForWrite,read_agrees]

theorem regular (valid : Objects.TypedArrays.validate slots w.load receiver = .normal x) :
    target .read slots w receiver = ⟨some x,false⟩ := by
  rw [target,read_agrees,valid]

theorem read_access (read : mode op = .read)
    (valid : Objects.TypedArrays.validate slots w.load receiver = .normal x)
    (index : Request S) (next : Location → S → Except Fault A × S) (s : S) :
    invoke op slots w receiver index next s =
      AtomicAccess.invoke op ⟨some x,false⟩ index next s := by
  rw [invoke,read,regular valid]

end JsProof.Test262.TypedImmutableAtomic
