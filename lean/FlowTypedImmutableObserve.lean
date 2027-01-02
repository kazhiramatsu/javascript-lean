import FlowTypedImmutableProbe

/-! Thread propertyHelper's operations through one heap. In particular
the follow-up read uses the bytes and capacity returned by [[Set]].
The final delete sees the heap returned by that read. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableProbe
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {d : Option Descriptor} {i : Nat}
open Objects (Calls)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Immutable (World)
open Objects.Assign (indexKey)
open TypedArrayWrite (fromHeap fromView)
open TypedImmutableDescriptor (Flags Probe Written Smaller view)
open ForOf.Resize (scalar)
variable {f : Flags} {x y : Datum} {e : Element} {le : Bool} {w : World}
  {p : TypedImmutableDescriptor.Program}
open Flow.Linear (isolate isolate_iff)
open Flow (Runs)
open TypedArrayOrdinary (State Store)
abbrev Result := Option Descriptor × Objects.Completion Objects.Value × Objects.Completion Bool × Objects.Completion Objects.Value ×
  Key × Bool × Store

def examine (lock : Protection) (a : Snapshot) (i : Nat) (y : Datum)
    (hook : TypedArrayWrite.Primitive State) (call : Calls State) (h : Store) : Code Unit Result :=
  let c := fromView a
  let key := indexKey i
  let recv := Objects.Value.object a.record.id
  (own lock a h key).bind fun d =>
    (isolate h (TypedStorage.read call a key recv 1)).bind fun before =>
    (isolate (fromHeap a before.2)
      (TypedReceiver.protectedSet lock hook call c 1 a.record.id key (.primitive y) recv)).bind fun write =>
    let now := c.snapshot write.2
    (isolate write.2.heap (TypedStorage.read call now key recv 1)).bind fun after =>
    (enumerate now i).bind fun name =>
    (isolate after.2 (TypedArrayDeleteComposition.remove now key)).bind fun erased =>
    .done (d,before.1,write.1,after.1,name,erased)

theorem preserved (ok : Exam lock a i x y f) (hook : TypedArrayWrite.Primitive State)
    (call : Calls State) (h : Store) :
    Trace (examine lock a i y hook call h) ()
      (some (f.data (.primitive x)), .normal (.primitive x), .normal false,
        .normal (.primitive x), indexKey i, false, h) () := by
  have read := Flow.VM.execution_iff.mp (ok.read State call h 1)
  exact Flow.VM.execution_iff.mpr <| Runs.bind_iff.mpr
    ⟨_,_,Flow.VM.execution_iff.mp (ok.own State h),
    Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨read,rfl⟩,
    Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (ok.refused State h hook call),rfl⟩,
    Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨read,rfl⟩,
    Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp ok.enumerated,
    Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (ok.retained h),rfl⟩,
      .done⟩⟩⟩⟩⟩⟩

end JsProof.Test262.ImmutableProbe
