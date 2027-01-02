import FlowTypedColumnPrepare
import FlowTypedStorageRead
import FlowTypedCtorNewObserve
import Test262TypedStaticValues

/-! The direct constructor receives the literal column. Conversion
visits and byte updates run in order, returning the converted values and
the complete write history. Reads quantify over all encodings admitted
by that history, including the concrete word encoding. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValuesComposition
open TypedStaticValues
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Objects.DataViews (Encoding History Admits)
open TypedArrayStates (target targetId)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require require_iff isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open ByteConversions (Column atIndex)
open TypedArrayFactoryComposition (followed required build build_iff)
variable {b : Batch} {h : Memory} {e : Element} {z : End TypedStaticValues.State}
  {xs ys : Column} {p : TypedStaticValues.Program} {le : Bool} {f : Factory}
open TypedColumn (input image Built)
open TypedColumnPlans (writes writes_iff)
open TypedSearchComposition (source source_iff)
open Objects.DataViews (Update)
variable {log : History}

def direct (xs : Column) (e : Element) (f : Factory) (le : Bool) :
    Code Unit (Column × History) :=
  (source (.list xs)).bind fun _ =>
    (build ((input false xs).sample e).request e f).bind fun view =>
      require (view.length = some xs.length) <| isolate [] (writes view le 0 xs)

theorem direct_iff :
    Trace (direct xs e f le) () (ys,log) () ↔ Built false xs ys e f le log := by
  rw [direct,followed,source_iff (e:=e)]
  constructor
  · rintro ⟨start,buildRun⟩
    obtain ⟨v,⟨⟩,made,body⟩ := Runs.bind_iff.mp (Flow.VM.execution_iff.mp buildRun)
    obtain ⟨ready,rfl⟩ := build_iff.mp (Flow.VM.execution_iff.mpr made)
    obtain ⟨length,written⟩ := require_iff.mp body
    exact ⟨start,ready,length,writes_iff.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp written).1)⟩
  · intro done
    exact ⟨done.source,Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
      ⟨_,(),Flow.VM.execution_iff.mp (build_iff.mpr ⟨done.allocated,rfl⟩),require_iff.mpr
        ⟨done.size,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (writes_iff.mpr done.writes),rfl⟩⟩⟩)⟩

def Images (b : Batch) (h : Memory) (e : Element) (xs : Column) :=
  ∀ le, ∃ log, Trace (direct h.extra.raw e .passthrough le) () (xs,log) () ∧
    Admits Update.word log ∧ ∀ pick : Encoding, Admits pick log →
      let a := image false h.extra.raw e .passthrough le pick log
      a.record = receipt b e ∧ TypedCtorNew.Projected e a ∧
      Trace (TypedCtorNewComposition.contents a xs) () () () ∧
      ∀ i x, atIndex xs i = some x → ∀ call : Objects.Calls Unit, ∀ heap fuel,
        TypedStorage.Read call a heap (Objects.Assign.indexKey i) target fuel
          (.normal (.primitive x)) heap

theorem images_iff : Images b h e xs ↔ Views b h e xs := by
  unfold Images Views
  refine forall_congr' fun le => exists_congr fun hist =>
    and_congr direct_iff (and_congr Iff.rfl (forall_congr' fun pick => forall_congr' fun _ => ?_))
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr TypedCtorNewComposition.contents_iff (forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
        forall_congr' fun _ => forall_congr' fun _ => TypedStorage.read_iff)))

end JsProof.Test262.TypedStaticValuesComposition
