import FlowTypedSliceDetachDispatch
import FlowTypedSpeciesEdit
import FlowTypedArrayFactoryBuild

/-! A holder can be populated before it becomes the receiver's
constructor, or edited afterward. In the former case its node survives
the assignment. Accessor installation is a separate branch. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetachComposition
open TypedSliceDetach
open TypedSpecies (initial resultId sourceBuffer outputBuffer)
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Span Transfer)
open Objects.TypedArrays.Species (Arguments)
open TypedArrayFamily (Factory Family Features)
open Flow.Linear (Code machine effect)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {a b : Task} {e : Element} {f : Factory} {h t : History}
open TypedSpecies (Memory)
open TypedSpeciesComposition (edit edit_iff modify_iff)
open TypedArrayFactoryComposition (actual build_iff)

inductive Prepared : Task → Memory → Prop
  | getterOnly {s : Scenario} {z : Memory} : Trace (edit getter) initial () z → Prepared ⟨s,.getter⟩ z
  | afterSample {k : Hook} {m z : Memory} : k ≠ Hook.getter → Trace (edit holder) initial () m →
      Trace (edit assign) m () z → Prepared ⟨.positive,k⟩ z
  | beforeSample {k : Hook} {s : Scenario} {m z : Memory} : k ≠ Hook.getter → s ≠ Scenario.positive →
      Trace (TypedSpeciesComposition.modify 3 assign) initial () m →
      Trace (edit holder) m () z → z.node 3 = m.node 3 → Prepared ⟨s,k⟩ z

theorem prepared_iff {z : Memory} : Prepared a z ↔ Installed a z := by
  constructor
  · intro seen
    cases seen with
    | getterOnly x => exact .getterOnly (edit_iff.mp (Flow.VM.execution_iff.mp x))
    | afterSample h x y =>
      exact .afterSample h (edit_iff.mp (Flow.VM.execution_iff.mp x))
        (edit_iff.mp (Flow.VM.execution_iff.mp y))
    | beforeSample h s x y same =>
      exact .beforeSample h s (modify_iff.mp (Flow.VM.execution_iff.mp x))
        (edit_iff.mp (Flow.VM.execution_iff.mp y)) same
  · intro seen
    cases seen with
    | getterOnly x => exact .getterOnly (Flow.VM.execution_iff.mpr (edit_iff.mpr x))
    | afterSample h x y =>
      exact .afterSample h (Flow.VM.execution_iff.mpr (edit_iff.mpr x))
        (Flow.VM.execution_iff.mpr (edit_iff.mpr y))
    | beforeSample h s x y same =>
      exact .beforeSample h s (Flow.VM.execution_iff.mpr (modify_iff.mpr x))
        (Flow.VM.execution_iff.mpr (edit_iff.mpr y)) same

def Allocated (q : TypedArraySetup.Request) (e : Element) (f : Factory) :=
  Trace (TypedArrayFactoryComposition.build q e f) () (actual q e f) ()

theorem allocated_iff {q : TypedArraySetup.Request} :
    Allocated q e f ↔ TypedArraySetup.Built q e f :=
  build_iff.trans ⟨And.left,fun ok => ⟨ok,rfl⟩⟩

end JsProof.Test262.TypedSliceDetachComposition
