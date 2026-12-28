import Test262AsyncGeneratorDrainJobs

/-!
Every delivered method request has a unique capability if the
caller provides distinct ids. The abstract order of completions
then predicts the actual suffix of the native job queue.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncGeneratorDrain
open Async (Outcome unitResult)

open AsyncGeneratorRequests (Record)
open PromiseSpec (Machine Represents)
variable {K : Type}

theorem prefix_unique {xs ys : List Nat} (h : (xs ++ ys).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | cons fresh rest =>
      exact .cons (fun j mem => fresh j (List.mem_append_left _ mem)) (ih rest)

theorem delivered_unique {es t rs} (h : run {} es = some (t,rs))
    (distinct : (es.flatMap Input.ids).Nodup) : (ids rs).Nodup := by
  rw [← fifo h] at distinct
  exact prefix_unique distinct

theorem scheduled {s : Async.State K} {m : Machine K} {rs}
    (rep : Represents s m) (pending : Pending m rs) (unique : (ids rs).Nodup) :
    ∃ t n, AsyncEdge.issue s (commands rs) = some t ∧ Represents t n ∧
      t.queue = s.queue ++ jobs m rs ∧ t.fresh = s.fresh := by
  obtain ⟨n,seg,q,size⟩ := segment pending unique
  obtain ⟨t,run,ok⟩ := seg.execute rep
  exact ⟨t,n,run,ok,ok.fifo.trans (q.trans (by rw [rep.fifo])),
    ok.count.trans (size.trans rep.count.symm)⟩

/-- One uninterrupted batch settles all its method promises.
Observers may also be attached after this batch. Such observers
are scheduled by the ready-promise rule when they are installed. -/
theorem batch {s : Async.State K} {m : Machine K} {q : State} {e t rs}
    (valid : q.Valid) (ran : step q e = some (t,rs))
    (rep : Represents s m) (pending : Pending m rs)
    (distinct : (q.view.ids ++ e.ids).Nodup) :
    ∃ u n, AsyncEdge.issue s (commands rs) = some u ∧ Represents u n ∧
      u.queue = s.queue ++ jobs m rs ∧ u.fresh = s.fresh := by
  rw [← (sound valid ran).2.order] at distinct
  exact scheduled rep pending (prefix_unique distinct)

/-- If there is no observer at settlement, no job is inserted. -/
theorem no_observer {m : Machine K} {i r}
    (h : m.slot i = some (.pending [])) : jobs m [(i,r)] = [] := by
  have empty : observers m i = [] := by rw [observers,h]
  rw [jobs,List.flatMap_cons]
  dsimp only
  rw [empty]
  rfl

end JsProof.Test262.AsyncGeneratorDrain
