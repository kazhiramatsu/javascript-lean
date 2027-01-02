import FlowTypedGetterDescriptor
import FlowDataViewNewInstall

/-! Observe a plain object, an array, an ArrayBuffer, and a DataView.
The view gets its own new backing buffer. Its byte geometry is checked
for every prototype before invoking the selected getter on the view. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetterComposition
open TypedGetter
open TypedArrayInstances (Getter initial)
open TypedArrayBrands (Store Observation number string)
open TypedArrayStates (Layout targetId firstId bufferId target)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Family Features)
open Flow.Linear (Code fetch effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {g : Getter} {h t : Store} {e : Element} {f : Factory}
  {n off : Nat} {trial : Trial} {p : TypedGetter.Program}
open TypedArrayBrands (Allocation)
open TypedArrayBrandComposition (applied)

def probe (g : Getter) (a : Allocation) : Code Store Observation :=
  .read fun s =>
    .write (s.push a) <| .read fun u =>
      require (u.slots s.next = none) <|
        applied (.object g.entry.id) (.object s.next) []

theorem probe_iff {a : Allocation} :
    Trace (probe g a) h (.fail .slot) (h.push a) ↔ Rejected g (h.push a) h.next := by
  rw [← denied_iff,Denied,Trace,Flow.VM.execution_iff,probe,Runs.read_iff,Runs.write_iff,
    Runs.read_iff,require_iff,Trace,Flow.VM.execution_iff]

def makeView (g : Getter) (proto : Objects.ObjectId) :=
  DataViewCreation.initializeView (dataInput g)
    (.done (Objects.DataViews.toIndex (.ofNat 0))) none
    (.done (.ok ⟨(underlying g).next,proto⟩))

theorem makeView_iff {id : Objects.ObjectId}
    {out : Except Objects.DataViews.Construction.Fault Objects.DataViews.Construction.View} :
    Trace (makeView g id) () out () ↔
      Objects.DataViews.Construction.Constructs (dataInput g) (createData g id) () (out,()) :=
  DataViewCreation.constructs (input:=dataInput g) (count:=none) (fun _ => rfl) .absent (fun _ => rfl)

def Receivers (g : Getter) :=
  Selected g ∧
  Trace (probe g .plain) (descriptor g) (.fail .slot) (plain g) ∧
  Trace (probe g .array) (plain g) (.fail .slot) (array g) ∧
  (buffer g).load (array g).next = .live 8 ∧
  Trace (probe g (.buffer (.live 8))) (array g) (.fail .slot) (buffer g) ∧
  (array g).next ≠ (buffer g).next ∧
  Trace (Flow.Linear.emit (fun s => (s.next,s.push (.buffer (.live 8)))))
    (buffer g) (buffer g).next (underlying g) ∧
  (∀ id, Trace (makeView g id) () (.ok ⟨⟨(underlying g).next,id⟩,
    ⟨(buffer g).next,0,some 8⟩⟩) ()) ∧
  (dataView g).node (underlying g).next =
    some (.allocated (.dataView (buffer g).next 0 8)) ∧
  Trace (probe g (.dataView (buffer g).next 0 8)) (underlying g) (.fail .slot) (dataView g)

theorem receivers_iff : Receivers g ↔ Four g := by
  constructor
  · rintro ⟨select,obj,arr,len,buf,diff,_,make,present,view⟩
    exact ⟨selected_iff.mp select,probe_iff.mp obj,probe_iff.mp arr,len,probe_iff.mp buf,diff,
      fun id => makeView_iff.mp (make id),present,probe_iff.mp view⟩
  · intro ok
    exact ⟨selected_iff.mpr ok.selected,probe_iff.mpr ok.object,probe_iff.mpr ok.list,
      ok.bytes,probe_iff.mpr ok.block,ok.different,Flow.Linear.trace_iff.mpr rfl,
      fun id => makeView_iff.mpr (ok.construct id),ok.present,probe_iff.mpr ok.view⟩

end JsProof.Test262.TypedGetterComposition
