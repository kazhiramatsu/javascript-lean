import FlowTypedWindowLookup
import FlowTypedSpeciesReturn
import FlowTypedRangeMove

/-! Allocate a distinct result or an aliased view with the exact
species arguments. Only slice copies bytes. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowComposition
open TypedWindow
open Objects.TypedArrays (Element Witness Capacity)
open Objects.TypedArrays.Window (Method Request Span)
open TypedArrayFamily (Family Factory Features)
open TypedSpecies (Input original)
open Objects.DataViews (Bytes)
open Flow.Linear (Code effect machine)
open DataViewFlow (Trace)
open GeneratorMeta (V num)
variable {e : Element} {f : Factory} {w : Witness} {q : Request} {m : Method}
  {a : Input} {env : Setup} {cut : Span} {h t : Memory} {le : Bool} {mem : Bytes}
open TypedSpeciesComposition (allocate allocate_iff)
open Objects.TypedArrays.Transfer (position)
open Flow.TypedRanges (Moves ascending)
open Flow.TypedTransfer (moves)
open TypedCtorNewComposition (expect expect_iff)

def Created (w : Witness) (cut : Span) (m : Method) :=
  let args := cut.arguments w.view m
  let dst := output w cut m
  Native w args dst ∧ Trace (expect (dst.length = some cut.count)) () () () ∧
    Trace (expect (dst.id ≠ w.id)) () () () ∧
    Trace (allocate 2 args dst id w) TypedSpecies.initial (.normal dst)
      (TypedSpecies.call 15 (.object 2) [] TypedSpecies.initial).2

theorem created_iff : Created w cut m ↔ Constructed w cut m := by
  unfold Created
  dsimp only
  rw [expect_iff,expect_iff,Trace,Flow.VM.execution_iff,allocate_iff]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun z => ⟨z.native,z.length,z.different,z.created⟩⟩

def Clone (w r : Witness) (cut : Span) (s t : Bytes) :=
  w.view.buffer ≠ r.view.buffer ∧ r.view.element = w.view.element ∧
  Moves (moves (position w.view cut.first) (position r.view 0) none
    (cut.count*w.view.element.bytes)) s t

theorem clone_iff {r : Witness} {s u : Bytes} :
    Clone w r cut s u ↔ Objects.TypedArrays.Window.Copied w r cut s u := by
  rw [Clone,Moves,Flow.Linear.store_trace,ascending,Option.some.injEq]
  exact ⟨fun ⟨apart,kind,eq⟩ => ⟨apart,kind,eq.symm⟩,
    fun hit => ⟨hit.apart,hit.same,hit.executed.symm⟩⟩

def Moved (w : Witness) (cut : Span) (n : Nat) (mem : Bytes) : Method → Prop
  | .slice =>
    (0 < cut.count → w.length = some n ∧ min cut.finish n = cut.finish) ∧
    Clone w (output w cut .slice) cut mem (post w cut mem .slice)
  | .subarray =>
    (output w cut .subarray).view.buffer = w.view.buffer ∧
    Trace (.done ()) mem () (post w cut mem .subarray)

theorem moved_iff {n : Nat} : Moved w cut n mem m ↔ Movement w cut n mem m := by
  cases m with
  | slice => exact and_congr Iff.rfl clone_iff
  | subarray =>
    exact ⟨fun ⟨ok,_⟩ => ⟨ok,rfl⟩,fun ⟨ok,_⟩ => ⟨ok,Flow.VM.execution_iff.mpr .done⟩⟩

end JsProof.Test262.TypedWindowComposition
