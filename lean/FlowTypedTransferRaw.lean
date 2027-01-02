import FlowTypedTransferDrive
import FlowTypedCtorCopyOctets
import FlowLinearOptional
import ObjectTypedTransferCall

/-! The equal-element-type path uses the source snapshot exactly when
the backing buffers alias. Thread its concrete bytes through the same
heap used by the surrounding set method. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedTransfer
open Linear (Code machine expansion effect sequence fetch require isolate isolate_eq)
open Objects (Heap ObjectId)
open Objects.TypedArrays (Slots Observe Witness witness)
open Objects.TypedArrays.Transfer (rawOps rawCopy Copied)
open Objects.DataViews (Bytes)
variable {a b : Witness} {start n m : Nat} {h t : Bytes} {slots : Slots} {load : Observe}

theorem clone_effect (a b : Witness) (start : Nat) (h : Bytes) :
    effect (clone a b start) h = some ((),rawCopy a b start h) :=
  Linear.trace_iff.mp (clone_iff.mpr rfl)

def copyBytes (slots : Slots) (load : Observe) (dst off src n : Nat) :
    Code (Heap Bytes) (Objects.Completion Unit) :=
  fetch (slots src) fun left =>
    fetch (slots dst) fun right =>
      let a := witness load src left
      let b := witness load dst right
      require (left.element = right.element ∧ a.length = some n) <|
        .read fun h =>
          (isolate h.extra (clone a b off)).bind fun r =>
            .write {h with extra:=r.2} (.done (.normal ()))

theorem copy_effect (slots : Slots) (load : Observe) (dst off src n : Nat) (h : Heap Bytes) :
    effect (copyBytes slots load dst off src n) h = (rawOps slots load).copy h dst off src n := by
  unfold copyBytes rawOps
  dsimp only
  apply Linear.lookup_eq
  intro left
  apply Linear.lookup_eq
  intro right
  rw [Linear.require_eq]
  apply Linear.continue_eq
  intro _
  rw [effect,sequence,isolate_eq,clone_effect]
  rfl

def rawPort (slots : Slots) (load : Observe) : Port Bytes :=
  {standard (rawOps slots load) with copy:=copyBytes slots load}

theorem raw_models (slots : Slots) (load : Observe) :
    Models (rawPort slots load) (rawOps slots load) :=
  let base := standard_models (rawOps slots load)
  ⟨base.fire,base.number,base.box,base.put,copy_effect slots load⟩

def Cloned (a b : Witness) (start n m : Nat) (h t : Bytes) :=
  a.view.element = b.view.element ∧ a.length = some n ∧ b.length = some m ∧
  start+n ≤ m ∧ VM.Trace expansion (VM.start (clone a b start) h) (VM.start (.done ()) t)

theorem cloned_iff : Cloned a b start n m h t ↔ Copied a b start n m h t := by
  rw [Cloned,clone_iff]
  constructor
  · rintro ⟨same,src,dst,fits,rfl⟩
    exact Objects.TypedArrays.Transfer.copied same src dst fits h
  · intro ok
    exact ⟨ok.same,ok.source,ok.target,ok.room,ok.transfer.exact⟩

end JsProof.Flow.TypedTransfer
