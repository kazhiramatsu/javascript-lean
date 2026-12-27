import Test262AsyncPromiseInputsPending

/-!
Results are tied to the actual first proposal or abrupt iterator path. Every requested listener and slot is accounted for. Independent host progress cannot be confused with empty-race progress.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseInputs
open AsyncPromiseOrder (State Entry every exists_of_any)
open Async (Outcome)

def Origin.Agrees (s : State) (r : Outcome) : Origin → Prop
  | .array identity g =>
    g.value ≠ identity ∧ AsyncPromiseOrder.expected g (s.rows g) = some r
  | .abrupt _ ex => r = .rejected ex.value

theorem agrees_ok {s : State} {r : Outcome} {o : Origin} (ok : agrees s r o = true) :
    o.Agrees s r := by
  cases o with
  | abrupt cap ex =>
    change r = .rejected ex.value
    exact of_decide_eq_true ok
  | array identity g =>
    obtain ⟨fresh,result⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨?_,of_decide_eq_true result⟩
    intro h
    rw [(Async.Value.same_iff _ _).mpr h] at fresh
    cases fresh

structure Delivered (c : Context) (s : State) (rejection : Bool)
    (tests : List Assertion) : Prop where
  result : ∃ r,
    s.world.tasks.lookup c.origin.cap.dest = some (.settled r) ∧
    c.origin.Agrees s r ∧ r.isRejection = rejection ∧
    (∃ e ∈ s.entries, e.listener.cap = c.watcher ∧ e.arg = r) ∧
    ∀ test ∈ tests, inspect c.origin s r test.probe = some true
  genuine : tests.isEmpty = false
  child : s.world.tasks.lookup c.watcher.dest = some (.settled Async.unitResult)
  quiescent : ∀ i ∈ List.range s.world.tasks.fresh, ∃ r,
    s.world.tasks.lookup i = some (.settled r)
  linked : ∀ l ∈ s.listeners, s.Delivered l

theorem observed_ok {c : Context} {s : State} {rejection tests}
    (ok : observed c s rejection tests = true) : Delivered c s rejection tests := by
  unfold observed at ok
  cases result : resultAt s c.origin.cap.dest with
  | none => rw [result] at ok; cases ok
  | some r =>
    rw [result] at ok
    obtain ⟨ok,links⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,slots⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,child⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,confirmed⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,genuine⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ok,seen⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨origin,arm⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨e,here,called⟩ := exists_of_any seen
    obtain ⟨token,arg⟩ := Bool.and_eq_true_iff.mp called
    refine ⟨⟨r,resultAt_iff.mp result,agrees_ok origin,beq_iff_eq.mp arm,
        ⟨e,here,beq_iff_eq.mp token,beq_iff_eq.mp arg⟩,?_⟩,
      AsyncPromiseOrder.negative genuine,resultAt_iff.mp (of_decide_eq_true child),
      fun i valid => slot_settled (every slots i valid),
      fun l member => AsyncPromiseOrder.delivered_ok (every links l member)⟩
    intro test member
    exact of_decide_eq_true (every confirmed _ member)

def Observations (c : Context) (s : State) : Client → Prop
  | .pending => Dormant c s
  | .inspect rejection tests _ _ => Delivered c s rejection tests

structure File.Post (f : File) (last : Snapshot) : Prop where
  result : Observations last.context last.state f.client
  drained : last.state.world.tasks.queue = []
  once : ∀ id, PromiseMethod.wins id last.state.world.trace ≤ 1
  noUnhandled : last.state.world.tasks.unhandled = []
  checks : last.state.world.host.checks = true
  reports : last.state.world.host.reports = [Async.undef]
  notified : f.client.direct = true ∨
    ∃ e ∈ last.state.entries, e.chosen = some .done ∧ e.arg = Async.unitResult

variable {f : File} {last : Snapshot}

theorem File.Success.post (ok : f.Success last) : f.Post last := by
  obtain ⟨run,done⟩ := ok
  unfold complete at done
  obtain ⟨ok,status⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨ok,host⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨result,notices⟩ := Bool.and_eq_true_iff.mp ok
  have valid : last.state.world.verdict = .complete := of_decide_eq_true status
  unfold PromiseMethod.World.verdict at valid
  cases drained : last.state.world.tasks.queue with
  | cons => rw [drained] at valid; cases valid
  | nil =>
    rw [drained] at valid
    obtain ⟨_,_,handled,checked,_⟩ := (Async.verdict_iff .normal last.state.world.observed).mp valid
    refine ⟨?_,drained,run.atMostOnce,handled,checked,beq_iff_eq.mp notices,?_⟩
    · cases shape : f.client with
      | pending => rw [shape] at result; exact pending_ok result
      | inspect => rw [shape] at result; exact observed_ok result
    · rw [Bool.or_eq_true] at host
      rcases host with direct | link
      · exact .inl direct
      · obtain ⟨e,here,notice⟩ := exists_of_any link
        exact .inr ⟨e,here,AsyncPromiseOrder.notice_ok notice⟩

-- The closed job queue has no external injection. No larger budget can
-- produce another event or resolve a pending empty race.
theorem File.Success.quiet (ok : f.Success last) (fuel : Nat) :
    (engine f last.context).run last.state fuel = some last.state :=
  Reactions.Engine.idle ok.post.drained fuel

theorem File.Success.empty_race (ok : f.Success last) (shape : f.client = .pending) :
    Dormant last.context last.state ∧
    (∃ e ∈ last.state.entries, e.chosen = some .done ∧ e.arg = Async.unitResult ∧
      related last.context e.listener.cap.dest = false) ∧
    ∀ fuel, (engine f last.context).run last.state fuel = some last.state := by
  have dormant := ok.post.result
  rw [shape] at dormant
  change Dormant last.context last.state at dormant
  refine ⟨dormant,?_,ok.quiet⟩
  rcases ok.post.notified with direct | ⟨e,here,chosen,arg⟩
  · rw [shape] at direct; cases direct
  · exact ⟨e,here,chosen,arg,dormant.skipped _ here⟩

end JsProof.Test262.AsyncPromiseInputs
