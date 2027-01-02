import FlowTypedSliceDetachInstall

/-! Separate failures during construction from failures after
successful construction, when a positive-length slice checks the
source again. Both use the same entry heap and hook log. -/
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
open Flow.SpeciesSelection (select select_iff)
variable {answer : Objects.Completion Witness} {reply : Objects.Completion Transfer}

def Selected (a : Task) :=
  Trace (select selection fire 0) (entry a) (.normal a.hook.constructor) (selected a)

theorem selected_iff : Selected a ↔
    Objects.SpeciesConstructor.Selected selection (entry a) 0 (.normal a.hook.constructor,selected a) := by
  rw [Selected,Trace,Flow.VM.execution_iff,select_iff (ops:=selection) dispatches,
    Objects.SpeciesConstructor.run_iff]

def Construct (a : Task) (e : Element) :=
  Trace (build a e a.hook.constructor (args a)) (selected a) (.normal (.object resultId)) (finalHeap a e)

theorem construct_iff :
    Construct a e ↔ (ops a e f).construct a.hook.constructor (args a) (selected a) =
      some (.normal (.object resultId),finalHeap a e) := by
  rw [Construct,Trace,Flow.VM.execution_iff]
  exact builder a e f _ _

def Allocates (a : Task) (e : Element) (f : Factory) (out : Objects.Completion Witness) :=
  Trace (Flow.TypedSpecies.produce (ops a e f) fire (build a e) (sample a e f) (args a))
    (entry a) out (finalHeap a e)

theorem allocates_iff : Allocates a e f answer ↔ Stage a e f answer :=
  Flow.TypedSpecies.produced dispatches (builder a e f)

def Response (a : Task) (e : Element) (f : Factory) (out : Objects.Completion Transfer) :=
  Trace (Flow.TypedWindows.invoke (ops a e f) fire (build a e) (sample a e f) a.run.span)
    (entry a) out (finalHeap a e)

theorem response_iff : Response a e f reply ↔ Responds a e f reply :=
  Flow.TypedWindows.invoked dispatches (builder a e f)

theorem distinct_failures (hit : Allocates a e f (.normal (result a e f))) :
    ¬ Allocates a e f .typeError := by
  intro bad
  have ok := Objects.TypedArrays.Species.run_iff.mpr (allocates_iff.mp hit)
  have no := Objects.TypedArrays.Species.run_iff.mpr (allocates_iff.mp bad)
  cases ok.symm.trans no

end JsProof.Test262.TypedSliceDetachComposition
