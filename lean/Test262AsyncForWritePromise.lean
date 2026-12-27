import Test262AsyncForWrite

/-!
The first promise is pending at launch. Its sole reaction starts the
source observer and the first returned result, passed on FIFO delivery,
is retained at quiescence. The queue can contain intervening adapter jobs.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForWrite
open AsyncForBinding (delivered)

-- The protocol allocates the request, adapter, and wrapper before it
-- subscribes the observer. Reaction 3 resolves the chained promise.
set_option maxHeartbeats 1000000 in
theorem first_subscriber {p : Program} {v} {c : AsyncGen.World}
    (call : AsyncGen.launch (protocol p v) = some c) :
    0 < c.tasks.fresh ∧ c.tasks.lookup 0 = some (.pending [.inspect 3]) := by
  unfold protocol at call
  cases form : p.form <;> rw [form] at call <;>
    cases item : transport v <;> rw [item] at call <;> cases call <;>
    exact ⟨Nat.zero_lt_succ _,rfl⟩

variable {p : Program} {strict helpers : Bool} {s t : World} {jobs : List Job}
  {r : Exit} {d final : Destructuring.State}

theorem Post.subscribed (h : Post p strict helpers s jobs t r d final) :
    ∃ reply before after,
      t.core.tasks.lookup 0 = some (.settled reply) ∧
      delivered p.form t.core r reply = true ∧
      jobs = s.core.tasks.queue ++ (before ++ [(.inspect 3,reply)] ++ after) := by
  obtain ⟨reply,stored,sent⟩ := h.reply
  obtain ⟨fresh,waiting⟩ := first_subscriber (launch_at h.execution.start).2.1
  rcases subscribers h.execution.steps fresh waiting with remains | ⟨out,pre,post,_,saved,run⟩
  · obtain ⟨_,pending⟩ := remains
    cases pending.symm.trans stored
  · have same := Async.Promise.settled.inj (Option.some.inj (saved.symm.trans stored))
    subst out
    exact ⟨reply,pre,post,stored,sent,run⟩

theorem Post.fulfilled (h : Post p strict helpers s jobs t (.ok ()) d final) :
    (p.form = .function ∧ t.core.tasks.lookup 0 = some (.settled Async.unitResult)) ∨
    (p.form = .generator ∧ ∃ id,
      t.core.tasks.lookup 0 = some (.settled (.fulfilled (.object id))) ∧
      t.core.result id = some ⟨Async.undef,true⟩) := by
  obtain ⟨reply,stored,sent⟩ := h.reply
  cases reply with
  | rejected => cases sent
  | fulfilled v =>
    cases form : p.form <;> rw [form] at sent
    · cases v with
      | scalar d => cases d <;> first | exact .inl ⟨rfl,stored⟩ | cases sent
      | _ => cases sent
    · cases v with
      | object id => exact .inr ⟨rfl,id,stored,of_decide_eq_true sent⟩
      | _ => cases sent

end JsProof.Test262.AsyncForWrite
