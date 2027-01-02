import JModelYieldProtocol

/-!
The VM reaches exactly the queries in a completed protocol receipt. A request is reached even if the host cannot provide a reply.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Delegation
open Test262
open YieldDelegate (Query Response Event Phase Host Receipt)
open Flow (Runs Visits)

variable {S A B : Type} {host : Host S} {s t : S} {q : Query}
  {p : Phase} {r : Receipt S} {n : Nat} {plan : Task S A} {k : A → Task S B} {a : A}

def Reached (host : Host S) (plan : Task S A) (s : S) (q : Query) :=
  ∃ u, Visits (expand host) plan s q u

theorem idle {f : S → Option (A × S)} {why : String} :
    ¬ Reached host (.action f why) s q := by
  rintro ⟨u,vis⟩
  cases vis with
  | read inner =>
    dsimp only at inner
    cases h : f s with
    | none => rw [h] at inner; cases inner
    | some pair =>
      rw [h] at inner
      cases inner with | write last => cases last

theorem bind (run : Runs (system host) plan s a t) :
    Reached host (plan.bind k) s q ↔ Reached host plan s q ∨ Reached host (k a) t q := by
  constructor
  · rintro ⟨u,h⟩
    rcases Visits.bind_iff.mp h with left | ⟨b,v,ran,right⟩
    · exact .inl ⟨u,left⟩
    · obtain ⟨rfl,rfl⟩ := run.deterministic ran
      exact .inr ⟨u,right⟩
  · rintro (⟨u,h⟩ | ⟨u,h⟩)
    · exact ⟨u,h.bind_left⟩
    · exact ⟨u,h.bind_right run⟩

theorem mapped {f : A → B} :
    Reached host (plan.bind fun a => .done (f a)) s q ↔ Reached host plan s q := by
  constructor
  · rintro ⟨u,h⟩
    rcases Visits.bind_iff.mp h with left | ⟨_,_,_,right⟩
    · exact ⟨u,left⟩
    · cases right
  · rintro ⟨u,h⟩; exact ⟨u,h.bind_left⟩

theorem asked {request : Query} {k : Response → Task S A} {reply : Response}
    (hit : host s request = some (reply,t)) :
    Reached host (.request request k) s q ↔ q = request ∨ Reached host (k reply) t q := by
  constructor
  · rintro ⟨u,h⟩
    cases h with
    | here => exact .inl rfl
    | inside sub => exact (idle (f := fun h => host h request) (host := host)
        (why := "unsupported delegated operation") ⟨u,sub⟩).elim
    | after body later =>
      obtain ⟨rfl,rfl⟩ := (query_iff.mpr hit).deterministic body
      exact .inr ⟨u,later⟩
  · rintro (rfl | ⟨u,h⟩)
    · exact ⟨s,.here⟩
    · exact ⟨u,.after (query_iff.mpr hit) h⟩

theorem first : Reached host (consume (n+1) p) s p.query := by
  rw [consume]
  exact ⟨s,.here⟩

theorem listed (tr : YieldDelegate.Trace host s p r) (enough : r.events.length ≤ n) :
    Reached host (consume n p) s q ↔ q ∈ r.events.map Event.query := by
  induction tr generalizing n with
  | stop hit move =>
    cases n with
    | zero => cases enough
    | succ n =>
      rw [consume,asked hit,move]
      change (_ ∨ _) ↔ q ∈ [_]
      rw [List.mem_singleton]
      refine ⟨?_,.inl⟩
      rintro (eq | ⟨_,v⟩)
      · exact eq
      · cases v with | read h => cases h
  | step hit move _ ih =>
    cases n with
    | zero => cases enough
    | succ n =>
      rw [consume,asked hit,move]
      change (_ ∨ _) ↔ q ∈ _ :: _
      rw [List.mem_cons]
      exact or_congr Iff.rfl (mapped.trans (ih (Nat.le_of_succ_le_succ enough)))

theorem reached_iff (tr : YieldDelegate.Trace host s p r) :
    Reached host (transact p) s q ↔ q ∈ r.events.map Event.query :=
  listed tr (bounded tr)

end JsProof.JSCert.Registered.Delegation
