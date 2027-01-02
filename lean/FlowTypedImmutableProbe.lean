import FlowTypedImmutableDelete
import FlowTypedImmutableSend
import FlowTypedStorageRead
import Test262TypedImmutableDescriptor

/-! One propertyHelper check under arbitrary hooks. A rejected write
and delete preserve their respective full input states, so the
post-check can read from precisely that snapshot. -/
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

structure Exam (lock : Protection) (a : Snapshot) (i : Nat) (x y : Datum) (f : Flags) : Prop where
  route : Trace (fetch (route (indexKey i)) .done) () (.numeric (.ofNat i)) ()
  valid : Trace (.read fun _ => .done (locate a.record (.ofNat i))) () (.hit i) ()
  attributes : f = ⟨false,true,false⟩
  own : ∀ (S : Type) (h : Heap S),
    Trace (own lock a h (indexKey i)) () (some (f.data (.primitive x))) ()
  read : ∀ (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat),
    TypedStorage.Read call a h (indexKey i) (.object a.record.id) fuel (.normal (.primitive x)) h
  enumerated : Trace (enumerate a i) () (indexKey i) ()
  candidate : Smaller x y
  refused : ∀ (S : Type) (h : Heap S) (hook : TypedArrayWrite.Primitive S) (call : Calls S),
    Trace (TypedReceiver.protectedSet lock hook call (fromView a) 1 a.record.id
      (indexKey i) (.primitive y) (.object a.record.id)) (fromHeap a h) (.normal false) (fromHeap a h)
  retained : ∀ s, Trace (TypedArrayDeleteComposition.remove a (indexKey i)) s false s

theorem exam_iff : Exam lock a i x y f ↔ Probe lock a i x y f := by
  have key : Trace (fetch (route (indexKey i)) .done) () (.numeric (.ofNat i)) () ↔
      TypedArrayIndex.Classified (indexKey i) (.numeric (.ofNat i)) := by
    rw [Trace,Flow.Linear.Query.trace,Flow.Linear.Query.read,TypedArrayIndex.classified_iff]
  have hit : Trace (.read fun _ => .done (locate a.record (.ofNat i))) () (.hit i) () ↔
      TypedArrayIndex.Valid a.record (.ofNat i) i := by
    rw [Trace,Flow.Linear.Query.trace]
    exact (Option.some.injEq _ _).to_iff.trans TypedArrayIndex.valid_iff
  constructor
  · exact fun t => ⟨key.mp t.route,hit.mp t.valid,t.attributes,
      fun S h => own_iff.mp (t.own S h),
      fun S c h n => TypedStorage.read_iff.mp (t.read S c h n),
      enumerate_iff.mp t.enumerated,t.candidate,
      fun S h g c => TypedReceiver.protected_iff.mp (t.refused S h g c),
      fun s => remove_iff.mp (t.retained s)⟩
  · exact fun t => ⟨key.mpr t.route,hit.mpr t.valid,t.attributes,
      fun S h => own_iff.mpr (t.own S h),
      fun S c h n => TypedStorage.read_iff.mpr (t.read S c h n),
      enumerate_iff.mpr t.enumerated,t.candidate,
      fun S h g c => TypedReceiver.protected_iff.mpr (t.refused S h g c),
      fun s => remove_iff.mpr (t.retained s)⟩

end JsProof.Test262.ImmutableProbe
