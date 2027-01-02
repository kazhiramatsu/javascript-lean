import FlowTypedCtorCopyOctets
import FlowLinearIsolate
import FlowLinearGuard
import ObjectTypedImmutableBytes

/-! The copy uses the exact byte-moving plan shared with mutable
typed arrays. On success it updates the source and destination
capacities and protects only the destination buffer. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedLocks
open Objects.TypedArrays (Slots Observe Witness View witness read)
open Objects.TypedArrays.Immutable (Access Protection Method)
open Linear (Code effect trace_iff expansion)

open Objects.TypedArrays.Immutable (World Fresh Transferred transfer transferred)
open Objects.TypedArrays.Transfer (rawCopy)
open Linear (require require_eq isolate isolate_eq)
open TypedTransfer (clone clone_iff)
variable {a b : Witness} {w t : World} {n : Nat}

def copy (a b : Witness) : Code World Unit :=
  .read fun w =>
    (isolate w.bytes (clone a b 0)).bind fun data =>
      .write {w with bytes := data.2} <|
        .read fun u =>
          .write {u with load := fun i => if i = a.view.buffer then .detached
            else if i = b.view.buffer then .live a.byteLength else u.load i} <|
          .read fun v =>
            .write {v with locked := fun i => if i = b.view.buffer then true else v.locked i}
              (.done ())

theorem copy_effect (a b : Witness) (w : World) :
    effect (copy a b) w = some ((),transfer w a b) := by
  have moves : effect (clone a b 0) w.bytes = some ((),rawCopy a b 0 w.bytes) :=
    trace_iff.mp (clone_iff.mpr rfl)
  rw [copy,effect,Linear.sequence,isolate_eq,moves]
  rfl

abbrev Ready (w : World) (a b : Witness) (n : Nat) :=
  w.load a.view.buffer = .live (n*a.view.element.bytes) ∧
  w.locked a.view.buffer = false ∧ a.view.buffer ≠ b.view.buffer ∧
  a.view.element = b.view.element ∧ a.length = some n ∧ b.length = some n ∧
  a.view.offset = 0 ∧ b.view.offset = 0 ∧ a.capacity = w.load a.view.buffer ∧
  b.capacity = .live (n*b.view.element.bytes) ∧ b.view.fixed = some n

theorem ready_iff : Ready w a b n ↔ Fresh w a b n :=
  ⟨fun ⟨sz,free,apart,k,old,new,x,y,u,v,f⟩ => ⟨sz,free,apart,k,old,new,x,y,u,v,f⟩,
    fun ok => ⟨ok.live,ok.usable,ok.apart,ok.same,ok.original,ok.full,ok.first,ok.next,
      ok.sourceCapacity,ok.targetCapacity,ok.fixed⟩⟩

def move (a b : Witness) (n : Nat) : Code World Unit := .read fun w =>
  require (Ready w a b n) (copy a b)

theorem move_iff :
    VM.Trace expansion (VM.start (move a b n) w) (VM.start (.done ()) t) ↔
      Transferred w t a b n := by
  rw [VM.execution_iff,move,Runs.read_iff,Linear.require_iff,Linear.runs_iff,
    copy_effect,Option.some.injEq,Prod.mk.injEq]
  exact ⟨fun ⟨ok,_,eq⟩ => eq ▸ transferred (ready_iff.mp ok),
    fun done => ⟨ready_iff.mpr done.start,rfl,done.ran.symm⟩⟩

end JsProof.Flow.TypedLocks
