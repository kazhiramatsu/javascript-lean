import JModelAtomicRetryMemory
import JModelAtomicRetryCheck
import JModelAtomicRetryQueue
import JModelAtomicGate

/-!
The separate wait-capability probe must take the immediate mismatch
branch. With nobody at byte offset four, the actual notification
returns zero and changes neither queues nor events.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicRetryIdle
open Test262 Test262.AtomicRetry
open AtomicAgent (View)
open AtomicWaitGate (Layout)
open AtomicImmediate (inspected)
open Objects.DataViews (zeros)
open Flow.Linear (machine)
open AsyncMachine (Ends)
variable {big : Bool} {checks : List Claim}

def Capable (big : Bool) : Prop :=
  let l : Layout := ⟨big,true,1⟩
  Ends (AtomicGate.check .wait l.target AtomicCell.firstIndex) () (.ok ⟨l.fixed.record,0,0⟩) () ∧
  AtomicImmediate.choose (AtomicImmediate.compared l 1) (inspected l 0).reply.result .infinity =
    some .mismatch

theorem capable_iff : Capable big ↔ Capability big :=
  and_congr_left' AtomicGate.check_iff

def Idle (checks : List Claim) : Prop :=
  let v := View.short
  let l := v.layout
  (Notice.mk (.nat 1) (.nat 1)).check l = some (4,.finite 1) ∧
  Ends (AtomicGate.check .load l.target AtomicCell.firstIndex) () (.ok (location l 0)) () ∧
  Ends (AtomicGate.check .add l.target AtomicCell.firstIndex) () (.ok (location l 0)) () ∧
  (∀ little rs, Ready v 1 0 rs →
    ∃ t, Flow.Runs machine (Flow.Series.compile (AtomicRetryMemory.record v.format
      (v.data little)) rs) zeros () t ∧ (v.data little).read t = 1 ∧
      (v.counter little).read t = 0) ∧
  ∀ s : SourceState, s.waiting 4 = [] →
    ∃ t, Flow.Runs machine (AsyncWaitWake.dispatch 0 4 (.finite 1)) s 0 t ∧
      t.events = s.events ∧ (∀ k, t.waiting k = s.waiting k) ∧
      AtomicRetryClaims.Checked checks [0] []

theorem idle_iff : Idle checks ↔ AtomicRetry.Idle checks := by
  constructor
  · rintro ⟨args,load,add,memory,notify⟩
    refine ⟨args,AtomicGate.check_iff.mp load,AtomicGate.check_iff.mp add,?_,?_⟩
    · intro little rs ready
      obtain ⟨t,run,a,b⟩ := memory little rs ready
      exact ⟨t,AtomicRetryMemory.serial_iff.mp run,a,b⟩
    · intro s free
      obtain ⟨t,run,events,queues,ok⟩ := notify s free
      rw [AsyncWaitWake.dispatch_iff.mp run]
      exact ⟨rfl,events,queues,AtomicRetryCheck.checked_iff.mp ok⟩
  · rintro ⟨args,load,add,memory,notify⟩
    refine ⟨args,AtomicGate.check_iff.mpr load,AtomicGate.check_iff.mpr add,?_,?_⟩
    · intro little rs ready
      obtain ⟨t,run,a,b⟩ := memory little rs ready
      exact ⟨t,AtomicRetryMemory.serial_iff.mpr run,a,b⟩
    · intro s free
      obtain ⟨zero,events,queues,ok⟩ := notify s free
      rw [zero] at ok
      exact ⟨_,AsyncWaitWake.dispatch_iff.mpr (Prod.ext zero rfl),events,queues,
        AtomicRetryCheck.checked_iff.mpr ok⟩

theorem empty_start (idle : Idle checks) :
    ∃ t, Flow.Runs machine (AsyncWaitWake.dispatch 0 4 (.finite 1)) fresh 0 t ∧
      t.events = fresh.events ∧ (∀ k, t.waiting k = fresh.waiting k) ∧
      AtomicRetryClaims.Checked checks [0] [] :=
  idle.2.2.2.2 fresh rfl

end JsProof.JSCert.Registered.AtomicRetryIdle
