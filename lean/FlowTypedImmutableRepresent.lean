import FlowTypedImmutableProbe
import FlowTypedFillSelect

/-! Transport propertyHelper evidence across pointwise memory
agreement. No assumptions are made about extensional equality of the
byte functions or the mutability of unrelated buffers. -/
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

theorem transfer_exam {t : World} (same : TypedFill.Same t.bytes w.bytes)
    (frozen : t.locked 2 = true) (ok : Exam w.locked (view w e 2 le) i x y f) :
    Exam t.locked (view t e 2 le) i x y f := by
  have src := exam_iff.mp ok
  have locked : t.locked (view t e 2 le).record.view.buffer = true := frozen
  have reads := fun (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat) =>
    (TypedFill.same_get (w := (view w e 2 le).record) (le := le) (h := h)
      (key := indexKey i) (fuel := fuel) same call (.object (view t e 2 le).record.id)).trans
      (src.read S call h fuel)
  refine exam_iff.mpr ⟨src.route,src.valid,src.attributes,?_,reads,src.enumerated,src.candidate,?_,?_⟩
  · intro S h
    have seen := (TypedArrayIndex.present (a := view t e 2 le) src.route src.valid h 0).2.2
      (fun _ _ _ q => (.typeError,q)) (.object (view t e 2 le).record.id)
    have old := seen.symm.trans (reads S (fun _ _ _ q => (.typeError,q)) h 0)
    have value := Objects.Completion.normal.inj (Prod.mk.inj (Option.some.inj old)).1
    rw [TypedImmutableIndex.own_numeric _ _ _ src.route,src.attributes,
      TypedImmutableIndex.present locked src.valid,value]
    rfl
  · intro S h hook call
    exact TypedImmutableIndex.blocked .here src.route locked _ _ _ _
  · intro h
    rw [TypedArrayDelete.removeAt,src.route.run]
    dsimp only [Bind.bind,Option.bind]
    change some ((TypedImmutableIndex.descriptor t.locked (view t e 2 le) _).isNone,h) = _
    rw [TypedImmutableIndex.present locked src.valid]
    rfl

end JsProof.Test262.ImmutableProbe
