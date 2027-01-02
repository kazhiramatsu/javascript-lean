import FlowTypedInPlaceSurfaceRetain
import FlowTypedInPlaceSurfacePrimitive
import FlowTypedTransferDirect

/-! The helper visits the ordered list of factories and element types.
Each visit sets up the actual receiver. The accompanying checks retain
the intermediate constructor results and the exact final memory. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceSurfaceComposition
open TypedInPlaceSurface
open TypedArrayFamily (Family Factory Features)
open Objects (Calls Heap Key)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open ByteConversions (Column)
open Flow.Linear (Code)
open DataViewFlow (Trace)
variable {family : Family} {e : Element} {f : Factory} {le : Bool} {i j n : Nat}
  {s t : Objects.DataViews.History} {w : Witness} {v : Fields} {x : Datum} {xs ys : Column}
open Flow.Linear (isolate isolate_iff)
open TypedTransferPlans (Direct direct_iff)
open TypedAnswerComposition (each_iff)
open TypedCtorNewComposition (acquire)

def Across (family : Family) (step : Bool → Factory → Element → Code Unit Unit)
    (side : Element → Factory → Bool → Prop) :=
  ∀ flags : Features, ∀ half le,
    Direct (step le) (fun f e => side e f le) (family.elements half)
      (TypedArraySetup.factories .mutable flags)

theorem across_iff {step : Bool → Factory → Element → Code Unit Unit}
    {side goal : Element → Factory → Bool → Prop}
    (one : ∀ e f le, (Trace (step le f e) () () () ∧ side e f le) ↔ goal e f le) :
    Across family step side ↔ All family goal := by
  unfold Across All
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun le =>
    (direct_iff (ok:=fun f e => goal e f le) (fun f e => one e f le)).trans each_iff.symm

def fields (n : Nat) (v : Fields) (i : Nat) (_ : Bool) (_ : Factory) (e : Element) :
    Code Unit Unit :=
  (acquire e (source n)).bind fun _ =>
    (isolate TypedArrayOrdinary.start (store v i)).bind fun _ => .done ()

theorem fields_iff :
    (Trace (fields n v i le f e) () () () ∧ After n v i e f le) ↔ Returned n v i e f le := by
  rw [fields,TypedArrayFactoryComposition.followed,← returned_iff]
  constructor
  · exact fun ⟨⟨a,_⟩,body⟩ => ⟨a,body⟩
  · rintro ⟨a,body⟩
    have placed := installed body.2.2.1
    exact ⟨⟨a,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨((),_),(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp placed,rfl⟩,.done⟩)⟩,body⟩

def prepare (xs : Column) (le : Bool) (f : Factory) (e : Element) :=
  (TypedSortComposition.create true xs e f le).bind fun _ => .done ()

theorem prepare_iff :
    (Trace (prepare xs le f e) () () () ∧ Sorted family xs ys e f le) ↔
    Override.Sorted family xs ys e f le := by
  rw [← sort_iff]
  constructor
  · exact And.right
  · intro body
    refine ⟨?_,body⟩
    obtain ⟨_,raw,s,_,made,_⟩ := body
    exact Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨(raw,s),(),Flow.VM.execution_iff.mp made,.done⟩)

end JsProof.Test262.TypedInPlaceSurfaceComposition
