import FlowResizeWindowNative
import FlowResizeCallbackTarget
import FlowTypedWindowRefresh

/-! Keep the receiver, selected constructor, argument count and
post-selection heap. Slice reloads the source capacity after creation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeWindow
open IteratorResize (Buffer Image Region Name extent)
open IteratorRegrow (Views)
open TypedRABWindow (Query Output cut target request initial output sub)
open TypedRABCallback (home selected source)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span Method)
open Objects.Resizable (Block)
open Values (Datum)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le derived : Bool} {r : Region} {s t : Buffer}
  {b d : Block} {a : Span} {q : Query} {vs : Views} {m : Method}
open TypedSpeciesComposition (fire dispatches allocate allocate_iff)
open TypedSpeciesDefault (returned fresh)
open TypedRABWindow (Choice Shares Refetch)

def Picked (derived : Bool) :=
  Trace (Flow.SpeciesSelection.select TypedSpecies.selection fire 0)
    (home derived) (.normal 2) (selected derived) ∧
    (selected derived).extra.calls = [⟨15,.object 2,[]⟩]

theorem picked_iff : Picked derived ↔ Choice derived := by
  rw [Picked,Choice,Trace,Flow.VM.execution_iff,Flow.SpeciesSelection.select_iff
    (ops:=TypedSpecies.selection) dispatches,Objects.SpeciesConstructor.run_iff]

def Shared (r : Region) (a : Span) (e : Element) (b : Block) (derived : Bool) :=
  let dst := target (sub r a) e b
  let args := a.arguments (r.view e) .subarray
  Trace (allocate 2 args dst id (source (r.record e b))) (home derived)
    (.normal dst) (selected derived)

theorem shared_iff : Shared r a e b derived ↔ Shares r a e b derived :=
  Flow.VM.execution_iff.trans allocate_iff

def reload (r : Region) (a : Span) (e : Element) (b : Block) :
    Code TypedSpecies.Memory (Objects.Completion Objects.TypedArrays.Window.Transfer) :=
  let dst := fresh e a.count
  let ops := {returned 2 (.size a.count) dst id with load := fun _ _ => .live b.size}
  Flow.TypedWindows.refresh ops (r.record e b) a dst

theorem reload_iff {h : TypedSpecies.Memory} :
    Trace (reload r a e b) h
      (.normal (if a.count = 0 then .empty (fresh e a.count)
        else .copy (fresh e a.count) (r.record e b) a.first a.count)) h ↔ Refetch r a e b := by
  rw [Trace,Flow.VM.execution_iff,reload]
  dsimp only
  rw [Flow.TypedWindows.refresh_iff,Option.some.injEq,Prod.mk.injEq,
    and_iff_left (Eq.refl h),Objects.TypedArrays.Window.refreshed_iff]
  rfl

end JsProof.Test262.ResizeWindow
