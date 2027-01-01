import FlowTypedIndexQuery
import Test262TypedArrayUpdateDetachEffect

/-! Explicit detachment reads the live bytes before losing access.
An object literal must already be a complete descriptor at this point. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayUpdateDetachComposition
open TypedArrayUpdateDetach
open Objects (Descriptor Key Object Heap)
open TypedArrayWrite (Layout fromView fromHeap)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {c : Layout} {s t : TypedArrayWrite.State Bool} {saved next : Option Descriptor}

def capture (c : Layout) : Capture → Code (TypedArrayWrite.State Bool) (Option Descriptor)
  | .empty => .done none
  | .literal d =>
    require (d.valid = true ∧ Objects.Properties.Fields.full d.complete = d) (.done (some d.complete))
  | .live key => .read fun r =>
    Flow.Linear.ask (TypedArrayIndexComposition.own (c.snapshot r) r.heap key) fun slot =>
      fetch slot fun d => .done (some d)

theorem capture_iff {src : Capture} :
    Flow.Runs machine (capture c src) s saved t ↔ Captured c s src saved ∧ t = s := by
  cases src with
  | empty =>
    constructor
    · intro run; cases run; exact ⟨.empty,rfl⟩
    · rintro ⟨ok,rfl⟩; cases ok; exact .done
  | literal d =>
    rw [capture,Flow.Linear.require_iff]
    constructor
    · rintro ⟨⟨valid,full⟩,done⟩; cases done; exact ⟨.literal valid full,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok with
      | literal valid full => exact ⟨⟨valid,full⟩,.done⟩
  | live key =>
    rw [capture,Flow.Runs.read_iff,Flow.Linear.ask_iff]
    constructor
    · rintro ⟨slot,ran,last⟩
      cases slot with
      | none => cases last
      | some d =>
        cases last
        exact ⟨.live (TypedArrayIndexComposition.own_iff.mp (Flow.Linear.Query.trace.mp ran)),rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok with
      | live hit =>
        exact ⟨_,Flow.Linear.Query.trace.mpr (TypedArrayIndexComposition.own_iff.mpr hit),.done⟩

end JsProof.Test262.TypedArrayUpdateDetachComposition
