import FlowTypedCtorCopyOctets
import FlowLinearStore
import ObjectTypedRangeLanes

/-! Walk overlapping ranges in place. The forward loop deliberately
uses the live source and no frozen prefix. In the descending loop the
highest live byte moves first. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedRanges
open Objects.TypedArrays
open Objects.TypedArrays.Transfer (Octets position lane)
open Objects.TypedArrays.Ranges (live Changed)
open Objects.ArrayRange (Copy)
open Objects.DataViews (Bytes)
open Linear (Code store store_trace)
variable {src dst : Octets} {h t : Bytes} {n len lo i : Nat} {v : View} {c : Copy}

theorem ascending (src dst : Octets) (n : Nat) (h : Bytes) :
    store (TypedTransfer.moves src dst none n) h = some (Ranges.ascending src dst h n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [TypedTransfer.moves,Linear.store_then,ih]
    rfl

def descend (src dst : Octets) : Nat → Nat → Code Bytes Unit
  | 0,_ => .done ()
  | n+1,lo => (descend src dst n (lo+1)).bind fun _ => .read fun h =>
    .write (dst.store h lo (src.cell h lo)) (.done ())

theorem descending (src dst : Octets) (n lo : Nat) (h : Bytes) :
    store (descend src dst n lo) h = some (Ranges.descending src dst h n lo) := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    rw [descend,Linear.store_then,ih]
    rfl

def move (src dst : Octets) (requested count : Nat) : Code Bytes Unit :=
  if Ranges.backward src dst requested then descend src dst count 0
  else TypedTransfer.moves src dst none count

theorem move_store (src dst : Octets) (len n : Nat) (h : Bytes) :
    store (move src dst len n) h = some (Ranges.move src dst len n h) := by
  rw [move,Ranges.move]
  split
  · exact descending ..
  · exact ascending ..

def copy (v : View) (c : Copy) (len : Nat) : Code Bytes Unit :=
  move (position v c.source) (position v c.target)
    (c.count*v.element.bytes) (live c len*v.element.bytes)

def Moves (cmd : Code Bytes Unit) (h t : Bytes) :=
  VM.Trace Linear.expansion (VM.start cmd h) (VM.start (.done ()) t)

theorem copied : Moves (copy v c len) h t ↔ Ranges.copy v c len h = t := by
  rw [Moves,store_trace,copy,move_store,Option.some.injEq]
  exact Iff.rfl

theorem placed (ok : Moves (copy v c len) h t) : Changed v c h (live c len) t := by
  cases copied.mp ok
  exact Ranges.copy_placed v c len h

theorem source_index (ok : Moves (copy v c len) h t) (le : Bool) (i : Nat) :
    (lane v le i).read t = (lane v le (Ranges.original c (live c len) i)).read h :=
  Ranges.read_original (placed ok) le i

end JsProof.Flow.TypedRanges
