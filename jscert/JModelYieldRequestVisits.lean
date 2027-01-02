import JModelYieldRequest

/-!
Script-local computation is silent at the iterator boundary. Only the delegated path sends protocol requests, ordered by its exact receipt.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Delegation
open Test262
open YieldDelegate (Query Response Event Phase Host Receipt)
open Flow (Runs Visits)

open YieldDelegate (Memory Launch Observation Delivery Next Requested)

variable {s t : Memory} {l : Launch} {obs : Observation} {n : Next} {q : Query}

theorem record_quiet {code : Flow.Linear.Code Memory Response} {events : List Event} :
    ¬ Reached YieldDelegate.host (record l events code) s q := by
  intro r
  exact local_quiet (mapped.mp r)

theorem delivered (h : Delivery s l (obs,t)) :
    Reached YieldDelegate.host (launch l) s q ↔ q ∈ obs.queries.map Event.query := by
  cases h with
  | bypass plan =>
    rw [launch,plan]
    exact ⟨fun r => (record_quiet r).elim, fun e => (by cases e)⟩
  | failed plan _ =>
    rw [launch,plan]
    exact ⟨fun r => (record_quiet r).elim, fun e => (by cases e)⟩
  | delegated plan trace _ =>
    rw [launch,plan]
    have body := transact_iff.mpr ⟨trace,rfl⟩
    constructor
    · rintro ⟨_,v⟩
      cases v with
      | write sub =>
        rcases (bind body).mp ⟨_,sub⟩ with yes | no
        · exact (reached_iff trace).mp yes
        · exact (record_quiet no).elim
    · intro e
      obtain ⟨_,vis⟩ := (reached_iff trace).mpr e
      exact ⟨_,.write (vis.bind_left)⟩

theorem requested (h : Requested s n (obs,t)) :
    Reached YieldDelegate.host (request n) s q ↔ q ∈ obs.queries.map Event.query := by
  obtain ⟨l,prep,del⟩ := h
  rw [← delivered del]
  constructor
  · rintro ⟨u,r⟩
    cases r with
    | read v =>
      dsimp only at v
      rw [prep] at v
      exact ⟨u,v⟩
  · rintro ⟨u,r⟩
    refine ⟨u,.read ?_⟩
    rw [prep]
    exact r

end JsProof.JSCert.Registered.Delegation
