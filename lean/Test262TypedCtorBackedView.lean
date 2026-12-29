import Test262TypedCtorCopyRun

/-!
A full fixed view can attach to an ordinary or a shared block. The
source scripts publish no reference to a concurrent writer. All reads
see initialization zeros and the same source bytes survive each copy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBacked
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory Features Visits)
open TypedArrayStates (targetId bufferId)
open TypedArrays.Construction (Geometry Initialized)
open TypedArrays.Species (big)
open TypedArrays.Copy (geometry target)
open TypedCtorCopy (destination)

def source (shared : Bool) (bytes : Nat) :=
  TypedCtorNew.Source.buffer ⟨shared,.bytes bytes⟩

def attached (e : Element) (bytes : Nat) :=
  Geometry.mk (some bufferId) (bytes / e.bytes)

def sample (e : Element) (bytes : Nat) := (attached e bytes).witness e targetId

def usable (bytes : Nat) (e : Element) := decide (bytes ≤ 4096 ∧ bytes % e.bytes = 0)

structure View (shared : Bool) (bytes : Nat) (e : Element) : Prop where
  backing : (source shared bytes).shared = shared
  made : (source shared bytes).allocation e
  indexed : Initialized e (.buffer bufferId bytes) (attached e bytes)
  prototype : TypedArrayInstances.PrototypeRead e (TypedArrayFamily.address .prototype e)
  view : (sample e bytes).view.buffer = bufferId
  measure : (sample e bytes).capacity = .live bytes
  count : (sample e bytes).length = some (bytes/e.bytes)
  initial : ∀ le i, TypedCtorCopy.readAt (sample e bytes) le i DataViews.zeros =
    TypedArrayResize.zeroValue e

theorem view {bytes e} (ok : usable bytes e = true) (shared : Bool) :
    View shared bytes e := by
  have made : (source shared bytes).allocation e :=
    TypedCtorNew.Source.allocated ok
  have info : DataViews.toIndex (.ofNat bytes) = .ok bytes ∧ bytes % e.bytes = 0 ∧
      bytes/e.bytes * e.bytes = bytes := made
  exact ⟨rfl,made,.attached info.2.1 info.2.2,TypedArrayInstances.prototype_read _,
    rfl,congrArg TypedArrays.Capacity.live info.2.2,(attached e bytes).live _ _,
    TypedCtorCopy.cleared _⟩

variable {shared : Bool} {bytes : Nat} {e d : Element}

theorem View.copied (ready : View shared bytes e) (same : big e = big d) (le : Bool) :
    TypedCtorCopy.Result (sample e bytes) d (bytes/e.bytes) le := by
  have init : Initialized d (.copy (sample e bytes)) (geometry (bytes/e.bytes)) :=
    .copied ready.count same
  have reply := TypedArrays.Copy.returned init destination
  have apart : bufferId ≠ destination+1 := by decide
  obtain ⟨h,written⟩ := TypedCtorCopy.copied init apart le
  exact ⟨init,reply.1,show destination ≠ targetId by decide,Ne.symm apart,reply.2,
    TypedCtorCopy.measured _ _,h,written,TypedCtorCopy.visible _ _ _ _ _⟩
end JsProof.Test262.TypedCtorBacked
