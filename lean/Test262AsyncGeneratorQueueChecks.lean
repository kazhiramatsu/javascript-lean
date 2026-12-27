import Test262AsyncGeneratorQueueEffects

/-!
The job bound is proved over arbitrary complete Runs, before consulting the acceptance predicate. It holds on failed and stalled executions as well. Pending here counts outstanding terminal jobs, including those whose input promise is still pending.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncGeneratorQueue
structure Progress (s t : Actor) (n : Nat) : Prop where
  bound : t.credit + n ≤ s.credit
  cost : s.score + n + t.log.pending = t.score + s.log.pending
  checked : t.log.checks = true → s.log.checks = true ∧ t.transcript = s.transcript

theorem Progress.next {s v t : Actor} {n : Nat} (one : Move s v) (more : Progress v t n) :
    Progress s t (n+1) := by
  refine ⟨Nat.le_trans (Nat.succ_le_succ more.bound) one.decreases,?_,?_⟩
  · apply Nat.add_right_cancel (m := v.log.pending)
    rw [Nat.add_right_comm _ t.log.pending v.log.pending,
      show s.score + (n+1) = s.score + 1 + n from by
        rw [Nat.add_comm n 1,Nat.add_assoc],
      Nat.add_right_comm _ n v.log.pending,one.balance,Nat.add_right_comm _ s.log.pending n,
      Nat.add_right_comm _ s.log.pending t.log.pending,more.cost,Nat.add_right_comm]
  · intro ok
    obtain ⟨prior,tail⟩ := more.checked ok
    obtain ⟨original,head⟩ := one.observable prior
    exact ⟨original,tail.trans head⟩

theorem history {p : Program} {s t : World} {js : List Job}
    (h : Reactions.Runs p.engine.engine s js t) : Progress s.data t.data js.length := by
  induction h with
  | idle => exact ⟨Nat.le_refl _,rfl,fun h => ⟨h,rfl⟩⟩
  | @next a b _ j _ _ _ sent _ ih =>
    obtain ⟨ops,transition⟩ := (AsyncEdge.sent sent).1
    have move : Move a.data b.data := advanced
      (fresh := a.tasks.fresh) (job := j) (ops := ops) transition
    exact Progress.next move ih

theorem launched {p : Program} {s : World} (h : p.engine.launch = some s) :
    Started {} p.links s.data := by
  obtain ⟨ops,first⟩ := (AsyncEdge.sent h).1
  have initial : p.launch.1 = s.data := congrArg Prod.fst (Option.some.inj first)
  rw [← initial,Program.launch]
  cases p.setup.promise with
  | none => exact started 0 _ _ _
  | pending | resolver => exact started 1 _ _ _

structure Accounting (p : Program) (t : Actor) (n : Nat) : Prop where
  budget : n ≤ 4 * p.links.length
  exact : n + t.log.pending = t.score
  checks : t.log.checks = true → t.transcript = expected p.links

theorem account {p : Program} {s t : World} {js : List Job}
    (initial : p.engine.launch = some s)
    (runs : Reactions.Runs p.engine.engine s js t) : Accounting p t.data js.length := by
  have before := launched initial
  have after := history runs
  have init : s.data.score = s.data.log.pending := by
    have eq := before.balance
    change s.data.score + 0 = 0 + s.data.log.pending at eq
    rw [Nat.zero_add] at eq
    exact eq
  refine ⟨?_,?_,fun ok => (after.checked ok).2.trans before.requests⟩
  · have bound : s.data.credit ≤ 0 + 4 * p.links.length := before.bound
    rw [Nat.zero_add] at bound
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans after.bound bound)
  · have eq := after.cost
    rw [init,Nat.add_comm s.data.log.pending,Nat.add_right_comm] at eq
    exact Nat.add_right_cancel eq

end JsProof.Test262.AsyncGeneratorQueue
