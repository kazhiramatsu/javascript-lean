import JModelUriThrow

/-!
The text of an error message may be different for every allocation.
Project the actual value, allocation and prototype check from a run.
Conversely any permitted catch supplies its own message witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.UriFailure
open Objects Test262 Test262.UriReject
open Test262.ErrorFamily (World Message)
open Values (Text)
open Flow.Linear (Code machine require require_iff)
open Flow (Runs)
variable {h t u : World} {s : Text} {m : UriCodec.Mode} {msg : Message}
  {a : UriReject.Program} {i n : Nat}

theorem caught_by (ready : Ready h) :
    Runs machine (attempt m s msg) h () t ↔
      Reject m s ∧ (h.build native.proto msg).2 = t := by
  obtain ⟨_,passed,_⟩ := trap ready msg
  rw [attempt,Runs.bind_iff]
  constructor
  · rintro ⟨(err|v),w,applied,test⟩
    · obtain ⟨bad,made⟩ := throws.mp applied
      cases made
      exact ⟨bad,(brand passed).mp test⟩
    · cases test
  · rintro ⟨bad,rfl⟩
    exact ⟨.error _,_,throws.mpr ⟨bad,rfl⟩,(brand passed).mpr rfl⟩

theorem caught_iff (ready : Ready h) :
    Caught m s h t ↔ ∃ message, Runs machine (attempt m s message) h () t := by
  constructor
  · rintro ⟨bad,message,_,made,_⟩
    cases made
    exact ⟨message,(caught_by ready).mpr ⟨bad,rfl⟩⟩
  · rintro ⟨message,ran⟩
    obtain ⟨bad,rfl⟩ := (caught_by ready).mp ran
    exact (catchable bad ready message).2

theorem allocated (ready : Ready h) (ran : Runs machine (attempt m s msg) h () t) :
    Ready t ∧ ∃ id, h.heap.node id = none ∧
      t.heap.node id = some (ErrorFamily.errorObject native.proto msg) ∧
      Runs machine (applyCodec m s msg) h (.error (.object id)) t ∧
      instanceOf t (.object id) := by
  obtain ⟨bad,rfl⟩ := (caught_by ready).mp ran
  obtain ⟨stable,passed,id,eq,absent,node⟩ := trap ready msg
  refine ⟨stable,id,absent,node,throws.mpr ⟨bad,?_⟩,eq ▸ passed⟩
  rw [← eq]
  rfl

theorem excludes_normal {v : Text} {message : Message}
    (normal : Runs machine (applyCodec m s msg) h (.ok v) t) (ready : Ready h) :
    ¬ Runs machine (attempt m s message) h () u := by
  intro step
  have bad := ((caught_by ready).mp step).1.2
  cases (returns.mp normal).2.1.unique bad

end JsProof.JSCert.Registered.UriFailure
