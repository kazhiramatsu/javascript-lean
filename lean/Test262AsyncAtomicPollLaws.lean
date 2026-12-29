import Test262AsyncAtomicPollJobs

/-!
Stale timeout jobs, repeat invocations, FIFO addition, final publication and deterministic prefix traces. The local rules permit arbitrary schedules.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicPoll
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper requests addAll)
open AsyncAtomicExpiry (expired)
open AtomicWaitGate (Layout)
open AsyncAtomicImmediate (Work Ledger Job unitResult arrayResult)
open Async (Outcome)

theorem State.stale (s : State) (i : Nat) (gone : sleeper 0 i ∉ s.archive.waiting 0) :
    s.due i = some s := by
  rw [State.due,inactive.mpr gone]; rfl

theorem State.mature (s : State) (i : Nat) (fired : timeout 0 0 i s.archive = (true,t))
    (pending : s.tasks.lookup i = some (.pending ks)) :
    ∃ u, s.due i = some u ∧ u.archive = t ∧
      u.tasks.lookup i = some (.settled (value expired)) ∧
      u.tasks.queue = s.tasks.queue ++ Async.jobs ks (value expired) ∧
      (∀ next, u.tasks.settle i next = some u.tasks) ∧
      u.reply = s.reply ∧ u.cells = s.cells := by
  let jobs := s.tasks.notify i ks (value expired)
  have delivered : s.tasks.settle i (value expired) = some jobs :=
    Async.State.settle_pending pending _ rfl
  have settled : jobs.lookup i = some (.settled (value expired)) := s.tasks.put_here i _
  refine ⟨{s with archive := t,tasks := jobs},?_,rfl,settled,rfl,
    Async.State.settle_ignored settled,rfl,rfl⟩
  rw [State.due,fired]
  exact repack delivered rfl

theorem State.alreadyCalled (s : State) (filled : cell s.cells i = some (some prior)) (x : Text) :
    s.store i x = some s := by
  rw [State.store,filled]; rfl

theorem State.beforeLast (s : State) (free : cell s.cells i = some none)
    (more : s.remaining = n+2) (x : Text) :
    ∃ t, s.store i x = some t ∧ t.tasks = s.tasks ∧ t.reply = s.reply ∧
      t.remaining = n+1 ∧ t.order = s.order ++ [i] ∧ cell t.cells i = some (some x) := by
  refine ⟨{s with cells := s.cells.set i (some x),remaining := n+1,order := s.order ++ [i]},?_,rfl,rfl,rfl,rfl,?_⟩
  · rw [State.store,free,more]; rfl
  · exact cell_set free _

theorem State.last (s : State) (free : cell s.cells i = some none)
    (one : s.remaining = 1) (handler : s.tasks.lookup 0 = some (.pending [.examine]))
    (x : Text) :
    ∃ t, s.store i x = some t ∧ t.remaining = 0 ∧ cell t.cells i = some (some x) ∧
      t.tasks.queue = s.tasks.queue ++ [(.examine,arrayResult)] ∧
      t.tasks.lookup 0 = some (.settled arrayResult) ∧ t.reply = s.reply := by
  let jobs := s.tasks.notify 0 [.examine] arrayResult
  refine ⟨{s with cells := s.cells.set i (some x),remaining := 0,tasks := jobs,order := s.order ++ [i]},?_,rfl,cell_set free _,rfl,
    s.tasks.put_here 0 _,rfl⟩
  rw [State.store,free,one]
  exact repack (x := none) rfl (repack (Async.State.settle_pending handler arrayResult rfl) rfl)

inductive Steps (k : Kind) : State → List Task → State → Prop where
  | nil : Steps k s [] s
  | cons : step k s a = some t → Steps k t xs u → Steps k s (a::xs) u

theorem drive_iff : drive k s xs = some t ↔ Steps k s xs t := by
  constructor
  · intro ok
    induction xs generalizing s with
    | nil => cases ok; exact .nil
    | cons a xs ih =>
      obtain ⟨_,one,rest⟩ := unpack ok
      exact .cons one (ih rest)
  · intro path
    induction path with
    | nil => rfl
    | cons one _ ih => exact repack one ih

theorem Steps.unique (a : Steps k s xs t) (b : Steps k s xs u) : t = u :=
  Option.some.inj ((drive_iff.mpr a).symm.trans (drive_iff.mpr b))

theorem Steps.append (a : Steps k s xs t) (b : Steps k t ys u) : Steps k s (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | cons step _ ih => exact .cons step (ih b)

theorem Steps.cut {xs ys : List Task} (path : Steps k s (xs ++ ys) u) :
    ∃ t, Steps k s xs t ∧ Steps k t ys u := by
  induction xs generalizing s with
  | nil => exact ⟨s,.nil,path⟩
  | cons a xs ih =>
    cases path with
    | cons first rest =>
      obtain ⟨t,b,c⟩ := ih rest
      exact ⟨_,.cons first b,c⟩

end JsProof.Test262.AsyncAtomicPoll
