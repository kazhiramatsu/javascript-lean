import Test262AsyncPromiseOrderPending

/-!
Every accepted client has a nonempty sequence of consecutive integers equal to the chronological pushes. At least one selected body performs the helper check. Each pending slot has an explicit race witness and all aggregate outcomes agree with the independent arrival rule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open PromiseMethod (Tag number successive)

def nth : Sequence → Nat → Option Async.Value
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n+1 => nth xs n

theorem successive_at {xs : Sequence} {start : Nat} (ok : successive start xs = true)
    {i : Nat} (valid : i < xs.length) : nth xs i = some (number (start+i+1)) := by
  induction xs generalizing i start with
  | nil => cases valid
  | cons v vs ih =>
    rw [successive] at ok
    obtain ⟨same,rest⟩ := Bool.and_eq_true_iff.mp ok
    cases i with
    | zero =>
      have head := (Async.Value.same_iff _ _).mp same
      rw [nth,head]
    | succ n =>
      have tail := ih rest (Nat.lt_of_succ_lt_succ valid)
      simp only [nth,tail,Nat.succ_add,Nat.add_succ]

theorem empty_of {xs : List α} (ok : xs.isEmpty = true) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons => cases ok

theorem notice_ok {e : Entry} (ok : e.notice = true) :
    e.chosen = some .done ∧ e.arg = Async.unitResult := by
  unfold Entry.notice at ok
  cases chosen : e.chosen with
  | none => rw [chosen] at ok; cases ok
  | some h =>
    rw [chosen] at ok
    cases h with
    | absent | code => cases ok
    | done => exact ⟨rfl,beq_iff_eq.mp ok⟩

structure State.Progress (s : State) : Prop where
  groups : s.groups.isEmpty = false
  results : ∀ g ∈ s.groups, ∃ r, expected g (s.rows g) = some r ∧
    s.world.tasks.lookup g.cap.dest = some (.settled r)
  listeners : ∀ l ∈ s.listeners, s.Delivered l ∨ s.Loser l
  pending : ∀ i ∈ List.range s.world.tasks.fresh, ∀ ks : List Tag,
    s.world.tasks.lookup i = some (.pending ks) →
    ∃ l ∈ s.listeners, (i = l.source ∨ i = l.cap.dest) ∧ s.Loser l

theorem State.progress_ok {s : State} (ok : s.progress = true) : s.Progress := by
  unfold progress at ok
  obtain ⟨ok,slots⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,links⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨someGroup,results⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨negative someGroup,fun g h => (agrees_iff s g).mp (every results _ h),?_,?_⟩
  · intro l h
    have allowed := every links _ h
    unfold completed at allowed
    rw [Bool.or_eq_true] at allowed
    rcases allowed with sent | loser
    · exact .inl (delivered_ok sent)
    · exact .inr (waiting_ok loser)
  · intro i h ks pending
    exact pending_only (every slots _ h) pending

structure State.Host (s : State) : Prop where
  drained : s.world.tasks.queue = []
  handled : s.world.tasks.unhandled = []
  checked : s.world.host.checks = true
  reports : s.world.host.reports = [Async.undef]
  source : ∃ e ∈ s.entries, e.chosen = some .done ∧ e.arg = Async.unitResult

theorem State.accepted {s : State} (ok : s.hostOK = true) : s.Host := by
  unfold hostOK at ok
  obtain ⟨ok,report⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,notices⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,checked⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨queue,unhandled⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,hit,yes⟩ := exists_of_any report
  exact ⟨empty_of queue,empty_of unhandled,checked,beq_iff_eq.mp notices,e,hit,notice_ok yes⟩

structure File.Post (f : File) (s : State) : Prop where
  progress : s.Progress
  host : s.Host
  nonempty : s.world.sequence.isEmpty = false
  numbered : ∀ i, i < s.world.sequence.length → nth s.world.sequence i = some (number (i+1))
  probe : ∃ e ∈ s.entries, Entry.probes checkedSequence e = true
  compare : s.entries.any (Entry.probes checkedArray) = f.compare
  sequence : s.world.sequence = PromiseMethod.pushes s.world.trace
  claims : ∀ key, PromiseMethod.wins key s.world.trace ≤ 1
  seen : ∀ e ∈ s.entries, e.listener ∈ s.listeners ∧
    ∃ pre during post, s.world.trace = pre ++ during ++ post ∧
      e.before = PromiseMethod.pushes pre ∧ e.after = e.before ++ PromiseMethod.pushes during ∧
      s.world.sequence = e.after ++ PromiseMethod.pushes post

theorem File.Success.post {f : File} {s : State} (ok : f.Success s) : f.Post s := by
  obtain ⟨run,done⟩ := ok
  unfold File.complete at done
  obtain ⟨done,compare⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨done,probe⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨done,ordered⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨done,nonempty⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨progress,host⟩ := Bool.and_eq_true_iff.mp done
  obtain ⟨pushes,claims⟩ := run.measured
  refine ⟨State.progress_ok progress,State.accepted host,negative nonempty,?_,
    exists_of_any probe,beq_iff_eq.mp compare,pushes,claims,fun _ e => run.cut e⟩
  intro i h
  have item := successive_at ordered h
  rw [Nat.zero_add] at item
  exact item

end JsProof.Test262.AsyncPromiseOrder
