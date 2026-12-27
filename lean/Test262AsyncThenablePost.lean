import Test262AsyncThenableEffects

/-!
The event-time snapshot matters. A handler can see fewer settled inputs than the final state. A certificate requires the actual sample to have the right polarity and satisfy each source assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open Async (Outcome)
open PromiseMethod (wins pushes used)

theorem empty_list {α : Type} {xs : List α} (ok : xs.isEmpty = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons _ _ => cases ok

theorem every {α : Type} {xs : List α} {p : α → Bool} (ok : xs.all p = true) :
    ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    intro a h
    cases h with
    | head => exact ok.1
    | tail _ h => exact ih ok.2 _ h

structure State.Idle (s : State) : Prop where
  drained : s.world.tasks.queue = []
  handled : s.world.tasks.unhandled = []
  resolved : ∀ i ∈ List.range s.world.tasks.fresh, ∃ r,
    s.world.tasks.lookup i = some (.settled r)

theorem State.idle {s : State} (done : s.quiet = true) : s.Idle := by
  unfold quiet at done
  obtain ⟨list,all⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨q,u⟩ := Bool.and_eq_true_iff.mp list
  refine ⟨empty_list q,empty_list u,?_⟩
  intro i slot
  have valid := every all i slot
  cases result : s.world.tasks.lookup i with
  | none => rw [result] at valid; cases valid
  | some p =>
    cases p with
    | pending _ => rw [result] at valid; cases valid
    | settled r => exact ⟨r,rfl⟩

def File.Observed (f : File) (t : State) (o : Sample) : Prop :=
  t.sample = some o ∧ t.world.tasks.lookup aggregateCap.dest = some (.settled o.value) ∧
  o.value.isRejection = f.client.rejection ∧
  ∀ x ∈ f.client.checks, x.evaluate f.operation o = some true

theorem File.observed {f : File} {s : State} (ok : s.sample.any (matchesNow f s) = true) :
    ∃ o, f.Observed s o := by
  cases snap : s.sample with
  | none => rw [snap] at ok; cases ok
  | some o =>
    rw [snap] at ok
    change matchesNow f s o = true at ok
    unfold matchesNow at ok
    obtain ⟨tests,valid⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨checked,_⟩ := Bool.and_eq_true_iff.mp tests
    refine ⟨o,snap,?_,(f.decide_iff o).mp (beq_iff_eq.mp checked)⟩
    cases result : s.world.tasks.lookup aggregateCap.dest with
    | none => rw [result] at valid; cases valid
    | some p =>
      cases p with
      | pending _ => rw [result] at valid; cases valid
      | settled r =>
        rw [result] at valid
        have same : r = o.value := beq_iff_eq.mp valid
        rw [same]

structure File.Post (f : File) (t : State) : Prop where
  idle : t.Idle
  checked : t.world.host.checks = true
  reports : t.world.host.reports = [Async.undef]
  coverage : t.rows.length = f.inputs.length
  counter : t.count = increments t.trace
  chronological : t.rows.reverse = items t.trace
  sequence : t.world.sequence = f.base.sequence ++ pushes t.world.trace
  unique : ∀ key, wins key t.world.trace = used t.world.claimed key ∧ wins key t.world.trace ≤ 1
  observed : ∃ o, samples t.trace = [o] ∧ f.Observed t o ∧ o.At t

theorem File.Success.post {f : File} {t : State} (ok : f.Success t) : f.Post t := by
  obtain ⟨run,done⟩ := ok
  unfold File.complete at done
  obtain ⟨done,snap⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨done,n⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨done,reports⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨idle,checks⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨count,rows,trace⟩ := run.account
  obtain ⟨seq,unique⟩ := run.measured
  obtain ⟨o,saw⟩ := File.observed snap
  refine ⟨State.idle idle,checks,beq_iff_eq.mp reports,Nat.eq_of_beq_eq_true n,
    count,rows,seq,unique,o,?_,saw,run.cut saw.1⟩
  rw [← trace,saw.1]
  rfl

end JsProof.Test262.AsyncThenable
