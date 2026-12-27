import Test262TlaRun
import ObjectAssignPlan

/-!
The value delivered by a module reaction must originate at settlement
of the module's own promise. A previously settled promise cannot generate
a second delivery, even when the value would match.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleAwait
open Objects

structure Delivered (before : Clock) (k : Turn) (r : Outcome) (after : Clock) : Prop where
  queued : before.engine.queue = [(k,r)]
  recorded : after.reverse = (k,r)::before.reverse
  drained : after.engine.queue = []
  tracker : after.engine.unhandled = before.engine.unhandled

theorem resumed {c k r last} (ok : resume c k = some (r,last)) : Delivered c k r last := by
  cases q : c.engine.queue with
  | nil =>
    unfold resume at ok
    rw [q] at ok
    contradiction
  | cons job rest =>
    obtain ⟨actual,v⟩ := job
    cases rest with
    | cons _ _ =>
      unfold resume at ok
      rw [q] at ok
      contradiction
    | nil =>
      by_cases same : actual = k
      · subst actual
        rw [resume_exact c k v q] at ok
        cases ok
        exact ⟨q,rfl,rfl,rfl⟩
      · unfold resume at ok
        rw [q] at ok
        simp [guard,same] at ok
        contradiction

theorem settled_message {s next : Queue} {id : Nat} {sent k received}
    (idle : s.queue = []) (transition : s.settle id sent = some next)
    (ready : next.queue = [(k,received)]) : sent = received := by
  cases found : s.lookup id with
  | none =>
    unfold Async.State.settle at transition
    rw [found] at transition
    contradiction
  | some p =>
    cases p with
    | settled prior =>
      rw [Async.State.settle_ignored found] at transition
      cases transition
      rw [idle] at ready
      contradiction
    | pending ks =>
      cases allowed : sent.supported with
      | false =>
        unfold Async.State.settle at transition
        rw [found] at transition
        change (guard (sent.supported = true) >>= fun _ => some _) = _ at transition
        rw [allowed] at transition
        contradiction
      | true =>
        rw [Async.State.settle_pending found sent allowed] at transition
        cases transition
        change s.queue ++ Async.jobs ks sent = _ at ready
        rw [idle,List.nil_append] at ready
        cases ks with
        | nil => contradiction
        | cons first rest =>
          change (first,sent)::Async.jobs rest sent = _ at ready
          exact congrArg Prod.snd (List.cons.inj ready).1

structure Completed (c : Clock) (r : Outcome) (last : Clock) : Prop where
  idle : c.engine.queue = []
  delivered : ∃ engine, c.engine.settle 0 r = some engine ∧
    Delivered {c with engine} .moduleDone r last
  tracked : last.engine.unhandled = []

theorem Completed.clean {c r last} (ok : Completed c r last) : clean last := by
  obtain ⟨_,_,done⟩ := ok.delivered
  exact ⟨done.drained,ok.tracked⟩

theorem completed {c sent received last} (ok : complete c sent = some (received,last)) :
    sent = received ∧ Completed c sent last := by
  unfold complete at ok
  obtain ⟨_,guarded,ok⟩ := Assign.bind_some_iff.mp ok
  have idle : c.engine.queue = [] := by
    cases q : c.engine.queue with
    | nil => rfl
    | cons _ _ => rw [q] at guarded; contradiction
  obtain ⟨engine,settled,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨r,after⟩,ready,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,tracked,eq⟩ := Assign.bind_some_iff.mp ok
  have empty : after.engine.unhandled = [] := by
    change guard (after.engine.unhandled.isEmpty = true) = _ at tracked
    cases q : after.engine.unhandled with
    | nil => rfl
    | cons _ _ => rw [q] at tracked; contradiction
  have delivered := resumed ready
  have same := settled_message idle settled delivered.queued
  change some (r,after) = some (received,last) at eq
  cases eq
  subst sent
  exact ⟨rfl,idle,⟨engine,settled,delivered⟩,empty⟩

end JsProof.Test262.ModuleAwait
