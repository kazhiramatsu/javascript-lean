import Test262AsyncPromiseOrderStart

/-!
World changes for each selected clause, each job and arbitrary finite drained executions. These apply to jobs which throw or propagate prior rejections as well as successful handlers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open PromiseMethod (World Pair Job Segment Delta)
open Async (Outcome bind_some)

variable {a b : World} {s t : State} {r out : Outcome} {cap : Pair}

theorem block_effect {arg : Async.Value} {code : List Command}
    (ok : block s arg a code = some (out,b)) : Segment a b := by
  induction code generalizing a with
  | nil => cases ok; exact .refl _
  | cons command rest ih =>
    cases command with
    | fail => cases ok; exact Segment.object _
    | push =>
      rw [block] at ok
      obtain ⟨_,step,ok⟩ := bind_some ok
      exact (Segment.append step).trans (ih ok)
    | returnSequence =>
      rw [block] at ok
      obtain ⟨valid,_,ok⟩ := bind_some ok
      cases valid with
      | true => cases ok; exact Segment.check _ true
      | false => cases ok; exact (Segment.check _ false).trans (Segment.object _)
    | assert =>
      rw [block] at ok
      obtain ⟨valid,_,ok⟩ := bind_some ok
      cases valid with
      | true => exact (Segment.check a true).trans (ih ok)
      | false => cases ok; exact (Segment.check _ false).trans (Segment.object _)

theorem callback_effect {h : Handler} (ok : callback s r h = some (out,b)) :
    Segment s.world b := by
  have count := Segment.log s.world (.argumentCount 1) rfl (fun _ => rfl)
  cases h with
  | absent => cases ok; exact .refl _
  | done =>
    cases ok
    exact count.trans (Segment.report _ (PromiseMethod.value r))
  | code =>
    rw [callback] at ok
    exact count.trans (block_effect ok)

theorem client_effect {link : Link} (ok : client s cap r link = some b) : Segment s.world b := by
  unfold client at ok
  obtain ⟨⟨_,_⟩,response,ok⟩ := bind_some ok
  exact (callback_effect response).trans (Segment.attempt ok)

theorem element_effect {g : Group} {i : Nat} (ok : element s cap g i r = some b) :
    Segment s.world b := by
  obtain ⟨_,_,_,result,job⟩ := element_at ok
  exact (close_effect result).trans (Segment.attempt job)

theorem response_effect {l : Listener} (ok : respond s l r = some b) :
    Segment s.world b := by
  unfold respond at ok
  cases route : l.route with
  | element => rw [route] at ok; exact element_effect ok
  | client => rw [route] at ok; exact client_effect ok

theorem handle_effect {j : Job} (ok : handle s j = some t) : Segment s.world t.world := by
  obtain ⟨_,_,_,response,rfl⟩ := (handle_iff s j t).mp ok
  exact response_effect response

variable {history : List Job} {f : File}

theorem job_effects (run : Reactions.Runs engine s history t) :
    Delta s.world.record t.world.record := by
  apply run.monotone (fun w => w.world.record) Delta Delta.refl (fun _ _ _ x y => x.trans y)
  intro w v j js _ step
  exact (handle_effect (s := pop w) (j := j) step).effects

theorem job_promises (run : Reactions.Runs engine s history t) :
    ∃ added, history = s.world.tasks.queue ++ added ∧
      Async.Change s.world.tasks t.world.tasks added := by
  apply Async.change_history (fun w => w.world.tasks) (fun _ => rfl) _ run
  intro w v j js q h
  have before : (pop w).world.tasks = { w.world.tasks with queue := js } := by
    change w.world.tasks.queue = j :: js at q
    change { w.world.tasks with queue := w.world.tasks.queue.tail } = _
    rw [q]
    rfl
  rw [← before]
  exact (handle_effect (s := pop w) (j := j) h).tasks

theorem settled {id : Nat} (run : Reactions.Runs engine s history t)
    (valid : id < s.world.tasks.fresh) (ready : s.world.tasks.lookup id = some (.settled r)) :
    t.world.tasks.lookup id = some (.settled r) := by
  obtain ⟨_,_,change⟩ := job_promises run
  exact change.retain valid ready

theorem fifo {id : Nat} {ks : List PromiseMethod.Tag} (run : Reactions.Runs engine s history t)
    (valid : id < s.world.tasks.fresh) (pending : s.world.tasks.lookup id = some (.pending ks)) :
    (∃ more, t.world.tasks.lookup id = some (.pending (ks ++ more))) ∨
    ∃ r before after, r.supported = true ∧ t.world.tasks.lookup id = some (.settled r) ∧
      history = s.world.tasks.queue ++ (before ++ Async.jobs ks r ++ after) := by
  obtain ⟨_,q,change⟩ := job_promises run
  rcases change.waiting valid pending with remains | ⟨r,l,b,ok,done,order⟩
  · exact .inl remains
  · exact .inr ⟨r,l,b,ok,done,by rw [q,order]⟩

theorem File.Execution.effects (run : f.Execution t) :
    Delta (({} : State).world.record) t.world.record := by
  obtain ⟨_,_,started,queue,_⟩ := run
  exact (Setup.launch (s := {}) (stmts := f.statements) started).native.effects.trans
    (job_effects queue)

theorem File.Execution.measured (run : f.Execution t) :
    t.world.sequence = PromiseMethod.pushes t.world.trace ∧
    ∀ key, PromiseMethod.wins key t.world.trace ≤ 1 := by
  obtain ⟨log,eq,seq,n⟩ := run.effects.winners
  change t.world.trace = log at eq
  rw [eq]
  refine ⟨seq,?_⟩
  intro key
  have count : 0 + PromiseMethod.wins key log ≤ 1 := n key
  rw [Nat.zero_add] at count
  exact count

end JsProof.Test262.AsyncPromiseOrder
