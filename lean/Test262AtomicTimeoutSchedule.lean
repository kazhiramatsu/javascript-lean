import Test262AtomicTimeoutFlow

/-!
Conservation of waiter identity, exact counts, and realization of every admitted order by two queues of operations around a single notification. The edition comparison assumes no extra record update before the final 2025 return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicTimeout
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Bytes zeros)
open AtomicAgent (View)
open AtomicNotify (Effect Waiter Count State)
open AtomicSuspend (admit resume2023 syncTail2025 notified timed)
open AtomicBatch (held called)


theorem Unique.left (ok : Unique (xs ++ ys)) : Unique xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases ok with
    | cons h ok => exact .cons (fun m => h (List.mem_append_left _ m)) (ih ok)

theorem Unique.right (ok : Unique (xs ++ ys)) : Unique ys := by
  induction xs with
  | nil => exact ok
  | cons x xs ih =>
    cases ok with
    | cons _ ok => exact ih ok

/-- Every worker performs its ready increment before the notifying agent's
    observation. The increment and joining the wait set are separate actions.
    Times are not part of this ordering model. -/
structure Schedule where
  early : List Nat
  expired : List Nat
  active : List Nat
  late : List Nat
  timedLater : List Nat
  deriving Repr, DecidableEq

structure Admitted (ids : List Nat) (count : Count) (m : Schedule) : Prop where
  once : Unique ids
  visits : (m.early ++ m.late).Perm ids
  before : Interval [] m.early m.active m.expired
  after : Interval (rest count m.active) m.late [] m.timedLater

theorem Admitted.atCut (ok : Admitted ids count m) :
    ((m.expired ++ m.active) ++ m.late).Perm ids := by
  have pre : m.early.Perm (m.expired ++ m.active) := ok.before.balance
  exact (pre.symm.append_right m.late).trans ok.visits

theorem Admitted.fresh (ok : Admitted ids count m) : Unique m.active :=
  (ok.once.reorder ok.atCut.symm).left.right

theorem Admitted.outcomes (ok : Admitted ids count m) :
    (winners count m.active ++ (m.expired ++ m.timedLater)).Perm ids := by
  have all := ok.atCut
  have post := ok.after.balance
  rw [List.append_nil] at post
  rw [← (partition count m.active).1,List.append_assoc,List.append_assoc] at all
  have other := ((post.symm.append_left (winners count m.active)).append_left m.expired).trans all
  rw [← List.append_assoc] at other
  rw [← List.append_assoc]
  exact (List.perm_append_comm.append_right m.timedLater).trans other

theorem Admitted.total (ok : Admitted ids count m) :
    hits count m.active + (m.expired ++ m.timedLater).length = ids.length := by
  have sz := ok.outcomes.length_eq
  rw [List.length_append,(partition count m.active).2] at sz
  exact sz

theorem Admitted.timeouts (ok : Admitted ids count m) :
    (m.expired ++ m.timedLater).length = ids.length - hits count m.active := by
  rw [← ok.total,Nat.add_sub_cancel_left]

structure Ordered (key : Nat) (count : Count) (m : Schedule)
    (s u v t : State S) : Prop where
  registrations : Trace key s m.early m.expired u
  live : u.waiting key = m.active.map held
  signal : Pulse key count m.active u v
  resumed : ∀ i, i ∈ winners count m.active →
    resume2023 (i+1) ⟨v.waiting key,notified⟩ true = some (notified,v.waiting key)
  remaining : Trace key v m.late m.timedLater t
  finished : t.waiting key = []
  elsewhere : ∀ j, j ≠ key → t.waiting j = s.waiting j
  events : t.events = s.events ++ (winners count m.active).map called
  payload : t.extra = s.extra

theorem Admitted.realized (ok : Admitted ids count m) {s : State S}
    (vacant : s.waiting key = []) :
    ∃ u v t, Ordered key count m s u v t := by
  obtain ⟨u,start,atCut⟩ := ok.before.realize (s := s) (key := key) vacant
  have step := pulse count m.active atCut
  obtain ⟨t,finish,done⟩ := ok.after.realize step.survivors
  refine ⟨u,_,t,start,atCut,step,fun i h => step.resumes ok.fresh h,finish,done,?_,?_,?_⟩
  · intro j ne
    rw [finish.frame.1 j ne,step.elsewhere j ne,start.frame.1 j ne]
  · rw [finish.frame.2.1,step.wakes,start.frame.2.1]
  · rw [finish.frame.2.2,step.untouched,start.frame.2.2]

theorem lost_update (other : i ∉ left) (right : List Nat) :
    resume2023 (i+1) ⟨(left ++ i::right).map held,notified⟩ false =
      some (timed,(left ++ right).map held) ∧
    syncTail2025 ⟨(left ++ i::right).map held,notified⟩ =
      (notified,(left ++ i::right).map held) ∧ timed ≠ notified :=
  ⟨times_out other right,rfl,by decide⟩

end JsProof.Test262.AtomicTimeout
