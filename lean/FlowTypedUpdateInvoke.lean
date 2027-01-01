import FlowTypedCallbackWriteDefine
import FlowLinearGuard
import Test262TypedArrayUpdateDefine

/-! Validate the chosen descriptor before DefineOwnProperty. Preserve
the boolean result for Reflect, and map a rejection to TypeError for
Object. An indexed set retains its own conversion-before-check order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayUpdateComposition
open TypedArrayUpdate
open Objects (Descriptor Key Object Heap)
open TypedArrayWrite (Layout fromView fromHeap)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
variable {S : Type} {c : Layout} {s t : TypedArrayWrite.State S} {saved next : Option Descriptor}

def attempt (c : Layout) (key : Key) (saved : Option Descriptor) :
    Event → Code (TypedArrayWrite.State S) Verdict
  | .set v => TypedWriteComposition.indexed abrupt c key v
  | .define object source =>
    fetch (source.resolve saved) fun d =>
      require (d.valid = true) <|
        (TypedWriteComposition.define abrupt c key d).bind fun result =>
          .done (report object result)

theorem invoked_iff {key : Key} {event : Event} {answer : Verdict} :
    Flow.Runs machine (attempt c key saved event) s answer t ↔
    Invoked c s key saved event answer t := by
  cases event with
  | set v =>
    constructor
    · intro run
      exact .set (TypedWriteComposition.indexed_iff.mp (Flow.VM.execution_iff.mpr run))
    · intro inv
      cases inv with
      | set issued =>
        exact Flow.VM.execution_iff.mp (TypedWriteComposition.indexed_iff.mpr issued)
  | define owner input =>
    constructor
    · intro run
      rw [attempt] at run
      cases resolved : input.resolve saved with
      | none => rw [resolved] at run; cases run
      | some d =>
        rw [resolved,fetch,Flow.Linear.require_iff,Flow.Runs.bind_iff] at run
        obtain ⟨valid,reply,u,ran,last⟩ := run
        cases last
        exact .define resolved valid (TypedWriteComposition.define_iff.mp
          (Flow.VM.execution_iff.mpr ran))
    · intro inv
      cases inv with
      | define resolved valid ran =>
        rw [attempt,resolved,fetch,Flow.Linear.require_iff,Flow.Runs.bind_iff]
        exact ⟨valid,_,_,Flow.VM.execution_iff.mp (TypedWriteComposition.define_iff.mpr ran),.done⟩

end JsProof.Test262.TypedArrayUpdateComposition
