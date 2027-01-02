import JModelAsyncMachine
import Test262IteratorStart

/-!
The input predicate follows from actual string conversion. For a RegExp witness the subject slot need not be fixed in advance. Successful conversion of the given primitive forces the captured text and its representation bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorOrigin
open Objects Test262
open IteratorObjects (Source Started Prepared)
open StringScripts (World proto getter)
open Strings.Composition (text)
open Values (Text)
open PrimitiveHome (key)

theorem original {S : Type} {ops : Strings.Ops S} {h t : Heap S} {s got : Text}
    (converted : Strings.toText ops h (text s) = some (.normal got,t)) :
    Strings.allowed s = true ∧ got = s ∧ t = h := by
  change ((if Strings.allowed s then some (Objects.Completion.normal s) else none).map
    (fun r => (r,h))) = some (.normal got,t) at converted
  cases ok : Strings.allowed s with
  | true =>
    rw [ok] at converted
    cases converted
    exact ⟨rfl,rfl,rfl⟩
  | false =>
    rw [ok] at converted
    cases converted

theorem permitted {x : Source} {h : World} (made : Prepared x h) :
    Strings.allowed x.input = true := by
  cases made with
  | string found created =>
    have good := Strings.Iteration.creates_iff.mpr created
    rw [Strings.Iteration.create] at good
    change (Strings.toText StringCalls.ops StringIteration.initial
      (text _)).map (Outcome.map Strings.Iteration.Cursor.ready) = _ at good
    obtain ⟨⟨r,t⟩,converted,finish⟩ := Assign.map_some good
    cases r with
    | normal s => exact (original converted).1
    | _ => cases finish
  | boxed => rfl
  | regexp cloned =>
    exact (original (ops := (StringFlags.ops (RegExpIterator.original false).2.scope).strings)
      (Strings.coerce_iff.mpr cloned.subject)).1

theorem started_iff {x : Source} : Started x ↔ Strings.allowed x.input = true :=
  ⟨fun h => permitted h.prepared,IteratorObjects.started⟩

end JsProof.JSCert.Registered.IteratorOrigin
