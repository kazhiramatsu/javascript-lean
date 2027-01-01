import FlowTypedUpdateDetachCause

/-! Conversion uses the real setter or definition path with the
same host hook. Only explicit detachment directly writes the state. -/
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

def trigger (c : Layout) : Trigger → Code (TypedArrayWrite.State Bool) (Option Descriptor)
  | .explicit src => (capture c src).bind fun slot => .read fun r =>
      .write (off r false) (.done slot)
  | .conversion definition key v mark expected =>
    require (expected = true) <|
      (if definition then TypedWriteComposition.define (hook v mark) c key converting
       else TypedWriteComposition.indexed (hook v mark) c key (.object 2)).bind fun answer =>
        require (answer = .normal true) (.done none)

theorem trigger_iff {trig : Trigger} :
    Flow.Runs machine (trigger c trig) s saved t ↔
      Caused c s trig saved ∧ t = off s trig.writes := by
  cases trig with
  | explicit src =>
    rw [trigger,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨slot,u,read,last⟩
      obtain ⟨prepared,rfl⟩ := capture_iff.mp read
      cases Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp last)
      exact ⟨.explicit prepared,rfl⟩
    · rintro ⟨start,rfl⟩
      cases start with
      | explicit prepared =>
        exact ⟨saved,s,capture_iff.mpr ⟨prepared,rfl⟩,.read (.write .done)⟩
  | conversion definition key v mark expected =>
    rw [trigger,Flow.Linear.require_iff,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨rfl,answer,u,run,last⟩
      obtain ⟨rfl,done⟩ := Flow.Linear.require_iff.mp last
      cases done
      cases definition with
      | false => exact set_iff.mp run
      | true => exact define_iff.mp run
    · rintro ⟨start,rfl⟩
      cases start with
      | set cast run =>
        exact ⟨rfl,.normal true,_,set_iff.mpr ⟨.set cast run,rfl⟩,
          Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩
      | define tag valid cast run =>
        exact ⟨rfl,.normal true,_,define_iff.mpr ⟨.define tag valid cast run,rfl⟩,
          Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩

end JsProof.Test262.TypedArrayUpdateDetachComposition
