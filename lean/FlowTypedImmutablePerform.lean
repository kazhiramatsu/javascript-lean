import FlowTypedImmutableAccess

/-! Branch on validation before running either continuation. The
denial law works for all user code, including code with side effects. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedLocks
open Objects.TypedArrays (Slots Observe Witness View witness read)
open Objects.TypedArrays.Immutable (Access Protection Method)
open Linear (Code effect trace_iff expansion)

open Objects (Heap)
variable {S A : Type} {m : Realm (Heap S)} {h t : Heap S}
  {x : Objects.Value} {op : Method} {out : Objects.Completion A}

structure Hooks (S A : Type) where
  method : Witness → Code (Heap S) (Objects.Completion A)
  offset : Nat → View → Code (Heap S) (Objects.Completion A)

def perform (m : Realm (Heap S)) (op : Method) (x : Objects.Value) (c : Hooks S A) :
    Code (Heap S) (Objects.Completion A) :=
  (enter m op x).bind fun
    | .denied _ => .done .typeError
    | .valid w => c.method w
    | .offset id view => c.offset id view

theorem perform_iff (c : Hooks S A) :
    VM.Trace expansion (VM.start (perform m op x c) h) (VM.start (.done out) t) ↔
      Objects.TypedArrays.Immutable.perform
        (Objects.TypedArrays.Immutable.enter (m.slots h) (m.load h) (m.locked h) op x)
        h (fun w => effect (c.method w)) (fun id v => effect (c.offset id v)) = some (out,t) := by
  rw [trace_iff,perform,Linear.sequence,enter_effect]
  cases Objects.TypedArrays.Immutable.enter (m.slots h) (m.load h) (m.locked h) op x <;>
    exact Iff.rfl

theorem stops {reason : Objects.TypedArrays.Immutable.Reason}
    (denied : VM.Trace expansion (VM.start (enter m op x) h) (VM.start (.done (.denied reason)) h))
    (c : Hooks S A) :
    VM.Trace expansion (VM.start (perform m op x c) h) (VM.start (.done out) t) ↔
      out = .typeError ∧ t = h := by
  rw [perform_iff,(enter_iff.mp denied).1,Objects.TypedArrays.Immutable.perform,Option.some.injEq,
    Prod.mk.injEq]
  exact ⟨fun ⟨x,y⟩ => ⟨x.symm,y.symm⟩,fun ⟨x,y⟩ => ⟨x.symm,y.symm⟩⟩

theorem set_offset {id : Nat} {v : View}
    (slot : read (m.slots h) x = some (id,v)) (ok : m.locked h v.buffer = false) (c : Hooks S A) :
    VM.Trace expansion (VM.start (perform m .set x c) h) (VM.start (.done out) t) ↔
    VM.Trace expansion (VM.start (c.offset id v) h) (VM.start (.done out) t) := by
  rw [perform_iff,Objects.TypedArrays.Immutable.enter.eq_def,slot]
  dsimp only
  rw [ok,trace_iff]
  exact Iff.rfl

end JsProof.Flow.TypedLocks
