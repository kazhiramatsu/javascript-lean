import FlowTypedWindowPrepare
import FlowTypedSpeciesCreate
import ObjectTypedWindowRefresh

/-! Typed slice rechecks the receiver only after a successful
TypedArraySpeciesCreate and only for a nonempty copy. The refreshed
capacity determines how many original elements remain readable. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.TypedWindows
open Objects (Heap Outcome)
open Objects.TypedArrays
open Objects.TypedArrays.Window (Method Request Span Transfer)
open Objects.TypedArrays.Ranges (Ops)
open Linear (Code effect sequence)
open TypedRanges (Port Models Action index endAt endAt_effect)
open Test262.TypedPrimitiveComposition (after after_effect)
open ObjectEffect (next chain)
open Effect (Implements)
open TypedSpecies (Builder ImplementsBuilder produce produce_iff)
open OrdinaryAccess (Dispatcher Dispatches)
variable {S Q R : Type} {sys : System (Heap S) Q R}
  {ops : Species.Ops S} {fire : Dispatcher S Q R} {build : Builder S Q R}

def refresh (ops : Species.Ops S) (w : Witness) (cut : Span) (result : Witness) :
    ObjectEffect.Code S Q R Window.Transfer :=
  if cut.count = 0 then .done (.normal (.empty result))
  else .read fun h =>
    let latest := Window.reload (ops.load h) w
    match latest.length with
    | none => .done .typeError
    | some n => .done (.normal (.copy result latest cut.first (min cut.finish n - cut.first)))

theorem refresh_iff (ops : Species.Ops S) (w cut result) :
    Implements sys (refresh ops w cut result)
      (fun h => some (Window.refresh (ops.load h) w cut result,h)) := by
  intro h out t
  dsimp only
  unfold refresh Window.refresh
  by_cases empty : cut.count = 0
  · rw [ite_eq_left empty,ite_eq_left empty]
    exact Implements.done _
  rw [ite_eq_right empty,ite_eq_right empty,Runs.read_iff]
  dsimp only
  cases (Window.reload (ops.load h) w).length <;> exact Implements.done _

def invoke (ops : Species.Ops S) (fire : Dispatcher S Q R) (build : Builder S Q R)
    (w : Witness) (cut : Span) :=
  next (produce ops fire build w (.size cut.count)) (refresh ops w cut)

theorem invoke_iff (ok : Dispatches sys fire ops.select.getter)
    (made : ImplementsBuilder sys ops build) (w cut) :
    Implements sys (invoke ops fire build w cut) (Window.invoke ops w cut) :=
  chain (produce_iff ok made _ _) (refresh_iff ops w cut)

theorem invoked {e : Expansion (Heap S) Q R}
    (ok : Dispatches (plain e) fire ops.select.getter)
    (made : ImplementsBuilder (plain e) ops build) {w cut h out t} :
    VM.Trace e (VM.start (invoke ops fire build w cut) h) (VM.start (.done out) t) ↔
      Window.Invoked ops w cut h (out,t) :=
  (Implements.trace (invoke_iff ok made w cut)).trans Window.invoked_iff

end JsProof.Flow.TypedWindows
