import Test262AsyncGeneratorRequestsBudget
import Test262AsyncGeneratorRequestsSchedule

/-!
The delivered request ids agree with issuance at every successful exit. This follows by induction over the actual React and Resume jobs. The list of source reaction sites is used only to check coverage, separately from generator order and promise FIFO order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorRequests
structure Completed (p : Program) (jobs : List Job) (s : State) : Prop where
  trace : s.history = jobs.map site
  sites : List.Perm (jobs.map site) p.sites
  responses : s.actor.stream.buffer.delivered.map Prod.fst = s.actor.stream.buffer.issued
  drained : s.actor.stream.buffer.pending = []
  ended : s.actor.stream.executing = false ∧ s.actor.stream.code = []
  collected : s.actor.log.waiting = []
  assertions : ∀ t ∈ s.actor.log.witnesses, t.actual = t.expected
  reported : s.actor.log.reports = [Async.undef]

theorem recorded {p : Program} {s t : World} {jobs : List Job}
    (e : AsyncEdge.Execution p.driver s jobs t) :
    t.data.actor.stream.Ordered ∧ t.data.history = jobs.map site := by
  apply e.post (fun d => d.actor.stream.Ordered) State.history site
  · intro initial ops h
    change some (launch p) = some (initial,ops) at h
    cases h
    exact ⟨p.ordered,rfl⟩
  · intro fresh x j y ops h ok
    change advance fresh x j = some (y,ops) at h
    unfold advance at h
    obtain ⟨⟨_,_⟩,transition,h⟩ := AsyncEdge.bind_some h
    cases h
    exact ⟨dispatch_ordered transition ok,rfl⟩

theorem empty_of_isEmpty {α : Type} {xs : List α} (ok : xs.isEmpty = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons => cases ok

theorem completed {p : Program} {s t : World} {jobs : List Job}
    (e : AsyncEdge.Execution p.driver s jobs t) : Completed p jobs t.data := by
  obtain ⟨order,events⟩ := recorded e
  have ok : p.accept t.data = true := e.accepted.1
  rw [Program.accept,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true,passed_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨checked,done⟩,collected⟩,drained⟩,quiet⟩,empty⟩,allSites⟩ := ok
  rw [events] at allSites
  have idle := empty_of_isEmpty drained
  have stop : t.data.actor.stream.executing = false := by
    cases value : t.data.actor.stream.executing with
    | false => rfl
    | true => rw [value] at quiet; cases quiet
  exact ⟨events,covered_order allSites,Buffer.Ordered.drained order idle,idle,
    ⟨stop,empty_of_isEmpty empty⟩,empty_of_isEmpty collected,checked,done⟩

theorem Completed.cost {p : Program} {js : List Job} {s : State} (h : Completed p js s) :
    js.length = p.sites.length := by
  have eq := h.sites.length_eq
  rw [List.length_map] at eq
  exact eq

end JsProof.Test262.AsyncGeneratorRequests
