import Test262AsyncGeneratorQueueChecks

/-!
Operational success is existence of an accepted FIFO execution, with no fuel argument. The bounded checker is complete for that predicate. Success determines the exact ordered list of iterator results and rejection identities and the exact number of reaction jobs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
theorem verified_iff (xs : List Async.Value) :
    verified xs = true ↔ ∀ x ∈ xs, x = Async.Value.object 0 := by
  induction xs with
  | nil => exact ⟨fun _ _ h => (by cases h),fun _ => rfl⟩
  | cons x xs ih =>
    rw [verified,Bool.and_eq_true,Async.Value.same_iff,ih]
    constructor
    · rintro ⟨ok,tail⟩ y h
      cases h with
      | head => exact ok
      | tail _ h => exact tail y h
    · intro ok
      exact ⟨ok x (.head _),fun y h => ok y (.tail _ h)⟩

structure Success (p : Program) (s : Actor) (n : Nat) : Prop where
  ready : ∃ cursor, s.port = .idle cursor
  allHandled : s.log.pending = 0
  recorded : s.log.seen = expected p.links
  caught : ∀ x ∈ s.log.caught, x = Async.Value.object 0
  checks : s.log.checks = true
  done : s.log.reports = [Async.undef]
  jobs : n = 2 * p.links.length + s.log.waits
  bound : n ≤ 4 * p.links.length

theorem Accounting.success {p : Program} {s : Actor} {n : Nat} (stats : Accounting p s n)
    (h : s.accept = true) : Success p s n := by
  rw [Actor.accept,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,verified_iff,decide_eq_true_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨quiet,ok⟩,caught⟩,pending⟩,once⟩ := h
  have ready : ∃ c, s.port = .idle c := by
    cases view : s.port with
    | idle c => exact ⟨c,rfl⟩
    | active => rw [view] at quiet; cases quiet
  obtain ⟨c,idle⟩ := ready
  have output := stats.checks ok
  rw [Actor.transcript,idle,Port.remaining,expected,List.map_nil,List.append_nil] at output
  refine ⟨⟨c,idle⟩,pending,output,caught,ok,once,?_,stats.budget⟩
  have balance := stats.exact
  rw [pending,Actor.score,idle,Port.count,output,expected,List.length_map] at balance
  exact balance

theorem Success.accept {p : Program} {s : Actor} {n : Nat} (post : Success p s n) :
    s.accept = true := by
  obtain ⟨c,view⟩ := post.ready
  rw [Actor.accept,view,post.checks,(verified_iff _).mpr post.caught,post.allHandled,post.done]
  rfl

theorem Program.check_iff (p : Program) : p.check = true ↔ p.Passes := by
  constructor
  · exact AsyncEdge.Driver.checked
  · rintro ⟨s,js,t,h⟩
    have cost := (account h.start h.steps).budget
    have ran := (h.replay _).mpr cost
    rw [check,AsyncEdge.Driver.check,ran,Option.any_some]
    exact decide_eq_true h.accepted

theorem Program.refuted {p : Program} (bad : p.check = false) : ¬ p.Passes :=
  fun ok => Bool.false_ne_true (bad.symm.trans (p.check_iff.mpr ok))

theorem Program.unfinished {p : Program} {n : Nat} {t : World} (run : p.engine.run n = some t)
    (outstanding : t.data.log.pending ≠ 0) : ¬ p.Passes := by
  apply AsyncEdge.Driver.refute run
  intro valid
  obtain ⟨s,js,launch,steps,_⟩ := AsyncEdge.Driver.sound run
  exact outstanding ((account launch steps).success valid.1).allHandled

end JsProof.Test262.AsyncGeneratorQueue
