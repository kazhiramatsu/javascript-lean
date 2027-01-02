import FlowTypedWindowRefresh
import FlowTypedWindowLookup
import FlowTypedArrayConcreteCreate
import FlowTypedSpeciesVisits
import FlowTypedSpeciesReturn
import FlowTypedSpeciesEdit
import Test262TypedSliceCast

/-! Constructor replacement before a full slice. Read the prototype
on the custom constructor and read constructor back on the resulting
object. Check the latter lookup also on its concrete family projection. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceCastComposition
open TypedSliceCast
open TypedSpecies (sourceBuffer outputBuffer resultId customId original selection)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Factory address projection)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {p : TypedSliceCast.Program} {k alt : Element} {f : Factory} {le : Bool}
  {a b : Witness} {h t : Bytes} {n i : Nat}
open Objects.SpeciesConstructor (ctorKey)
open TypedSpeciesComposition (edit edit_iff fire dispatches returning returning_ok)
open GeneratorMeta (key)
open TypedArrayConcreteComposition (create create_iff)
open TypedSpeciesDefault (fresh)
open TypedSpecies (call)

def Proto :=
  TypedIntrinsic.Read call stored customId (key "prototype") 4 (.normal (.object protoId)) stored

def Back :=
  TypedIntrinsic.Read call returned resultId ctorKey 4 (.normal (.object customId)) returned

def Setup :=
  Trace (edit (.write .own (.object 3))) initial () holder ∧
  Trace (edit (.write .species (.object customId))) holder () stored ∧
  Trace (Flow.SpeciesSelection.select selection fire 0) stored (.normal customId) stored ∧
  Proto ∧ Back ∧ customId ≠ 2

theorem setup_iff : Setup ↔ Installed := by
  rw [Setup,Trace,Flow.VM.execution_iff,edit_iff,Trace,Flow.VM.execution_iff,edit_iff,
    Trace,Flow.VM.execution_iff,Flow.SpeciesSelection.select_iff (ops:=selection) dispatches,
    Objects.SpeciesConstructor.run_iff,Proto,Back,TypedIntrinsic.trace_iff,TypedIntrinsic.trace_iff]
  exact ⟨fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩,fun ok =>
    ⟨ok.assigned,ok.assignedSpecies,ok.selected,ok.prototype,ok.constructorRead,ok.different⟩⟩

def Concrete (k : Element) :=
  let s := projection k .prototype (.named "constructor")
  ∀ fn : Objects.Calls Unit,
    Trace (Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch fn) (address .prototype k)
      ctorKey (.object resultId) 1) s (.normal (.object (address .constructor k))) s

theorem concrete_iff : Concrete k ↔ Lookup k := by
  apply forall_congr'
  intro fn
  rw [Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches fn),
    Objects.get_iff]

def Construct (k : Element) (n : Nat) :=
  let s := TypedArrayInstances.initial
  Trace (create (fun _ _ _ s => (.normal (.object 0),s)) k n) s () (s.withArray k n) ∧ Concrete k ∧ Proto ∧ Back

theorem construct_iff : Construct k n ↔ Native k n := by
  unfold Construct
  dsimp only
  rw [Trace,Flow.VM.execution_iff,create_iff,concrete_iff,Proto,Back,TypedIntrinsic.trace_iff,
    TypedIntrinsic.trace_iff]
  exact ⟨fun ⟨⟨a,_⟩,b,c,d⟩ => ⟨a,b,c,d⟩,fun ok =>
    ⟨⟨ok.real,rfl⟩,ok.read,ok.localProto,ok.localCtor⟩⟩

def invoke (a : Witness) (k : Element) (n : Nat) :=
  Flow.TypedWindows.invoke (ops a k n) fire (returning customId (.size n) (fresh k n) allocate)
    a (allCells n)

theorem invoked {out : Objects.Completion Objects.TypedArrays.Window.Transfer} :
    Trace (invoke a k n) stored out returned ↔
      Objects.TypedArrays.Window.Invoked (ops a k n) a (allCells n) stored (out,returned) :=
  Flow.TypedWindows.invoked (ops:=ops a k n) dispatches (returning_ok customId (.size n) (fresh k n) allocate)

end JsProof.Test262.TypedSliceCastComposition
