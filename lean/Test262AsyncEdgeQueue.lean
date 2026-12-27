import Test262PromiseFrame
import Test262AsyncSyntax

/-! Common native-promise driver for the two for-await clients.
Commands issue synchronous operations on the shared promise store. Only
the engine may remove a reaction from its FIFO. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncEdge
open Reactions
open Async (Outcome)

inductive Op (K : Type) where
  | alloc
  | settle (id : Nat) (result : Outcome)
  | on (id : Nat) (tag : K)

structure World (K D : Type) where
  data : D
  tasks : Async.State K

abbrev Transition (K D : Type) := Option (D × List (Op K))

structure Driver (K D : Type) where
  start : Transition K D
  next : Nat → D → Async.Job K → Transition K D
  accept : D → Bool

variable {K D : Type}

theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β}
    (h : (x >>= f) = some b) : ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a,rfl,h⟩

theorem guard_true {q : Prop} [Decidable q] {u : Unit} (h : guard q = some u) : q := by
  by_cases ok : q
  · exact ok
  · simp only [guard,ok] at h
    cases h

def Op.apply (s : Async.State K) : Op K → Option (Async.State K)
  | .alloc => some s.alloc
  | .settle i r => s.settle i r
  | .on i k => s.subscribe i k

def issue (s : Async.State K) : List (Op K) → Option (Async.State K)
  | [] => some s
  | op :: ops => do issue (← op.apply s) ops

theorem issued {s t : Async.State K} {ops} (h : issue s ops = some t) : Async.Local s t := by
  induction ops generalizing s with
  | nil => cases h; exact Async.Local.refl _
  | cons op ops ih =>
    rw [issue] at h
    obtain ⟨u,action,rest⟩ := bind_some h
    have step : Async.Local s u := by
      cases op with
      | alloc => cases action; exact Async.Local.alloc _
      | settle => exact Async.Local.settle action
      | on => exact Async.Local.subscribe action
    exact step.trans (ih rest)

def send (s : Async.State K) (out : Transition K D) : Option (World K D) := do
  let (data,ops) ← out
  return ⟨data,← issue s ops⟩

theorem sent {s : Async.State K} {out : Transition K D} {t : World K D}
    (h : send s out = some t) :
    (∃ ops, out = some (t.data,ops)) ∧ Async.Local s t.tasks := by
  unfold send at h
  obtain ⟨⟨d,ops⟩,next,h⟩ := bind_some h
  obtain ⟨_,done,h⟩ := bind_some h
  cases h
  exact ⟨⟨ops,next⟩,issued done⟩

def pop (s : World K D) : World K D := {s with tasks := {s.tasks with queue := s.tasks.queue.tail}}

def Driver.engine (d : Driver K D) : Engine (World K D) (Async.Job K) :=
  ⟨fun s => s.tasks.queue,pop,fun s j => send s.tasks (d.next s.tasks.fresh s.data j)⟩

def Driver.launch (d : Driver K D) := send {} d.start

def Driver.run (d : Driver K D) (fuel : Nat) : Option (World K D) := do
  d.engine.run (← d.launch) fuel

def Driver.valid (d : Driver K D) (w : World K D) : Prop :=
  d.accept w.data = true ∧ w.tasks.unhandled = []

instance (d : Driver K D) (w : World K D) : Decidable (d.valid w) := by
  unfold Driver.valid
  infer_instance

def Driver.check (d : Driver K D) (fuel : Nat) : Bool :=
  (d.run fuel).any (fun w => decide (d.valid w))

structure Execution (d : Driver K D) (s : World K D) (jobs : List (Async.Job K))
    (t : World K D) : Prop where
  start : d.launch = some s
  steps : Runs d.engine s jobs t
  accepted : d.valid t

def Driver.Passes (d : Driver K D) : Prop := ∃ s jobs t, Execution d s jobs t

variable {d : Driver K D} {s t u : World K D} {jobs : List (Async.Job K)}

theorem Driver.sound {n : Nat} (h : d.run n = some t) :
    ∃ first history, d.launch = some first ∧ Runs d.engine first history t ∧
      history.length ≤ n := by
  unfold Driver.run at h
  obtain ⟨first,start,h⟩ := bind_some h
  obtain ⟨log,steps,budget⟩ := Engine.sound h
  exact ⟨first,log,start,steps,budget⟩

theorem Driver.checked {n : Nat} (h : d.check n = true) : d.Passes := by
  unfold Driver.check at h
  cases eval : d.run n with
  | none => rw [eval] at h; cases h
  | some t =>
    rw [eval,Option.any_some] at h
    obtain ⟨first,log,start,steps,_⟩ := Driver.sound eval
    exact ⟨first,log,t,start,steps,of_decide_eq_true h⟩

theorem Driver.refute {n : Nat} (h : d.run n = some t)
    (bad : ¬ d.valid t) : ¬ d.Passes := by
  rintro ⟨first,log,last,ok⟩
  obtain ⟨other,history,start,steps,_⟩ := Driver.sound h
  have eq := Option.some.inj (start.symm.trans ok.start)
  subst other
  have final := (steps.deterministic ok.steps).2
  subst last
  exact bad ok.accepted

theorem Execution.deterministic {first : World K D} {other : List (Async.Job K)}
    (a : Execution d s jobs t) (b : Execution d first other u) :
    s = first ∧ jobs = other ∧ t = u := by
  have eq := Option.some.inj (a.start.symm.trans b.start)
  subst first
  exact ⟨rfl,a.steps.deterministic b.steps⟩

theorem Execution.replay (h : Execution d s jobs t) (n : Nat) :
    d.run n = some t ↔ jobs.length ≤ n := by
  unfold Driver.run
  rw [h.start]
  constructor
  · intro eval
    exact (h.steps.budget n).mp ⟨t,eval⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact h.steps.replay extra

theorem Execution.queue (h : Execution d s jobs t) :
    ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added := by
  apply Async.change_history (fun w => w.tasks) (fun _ => rfl) _ h.steps
  intro w v j js pending step
  have popped : (pop w).tasks = {w.tasks with queue := js} := by
    change {w.tasks with queue := w.tasks.queue.tail} = _
    change w.tasks.queue = _ at pending
    rw [pending]
    rfl
  rw [← popped]
  exact (sent step).2

theorem Execution.post {A : Type} (h : Execution d s jobs t)
    (inv : D → Prop) (path : D → List A) (mark : Async.Job K → A)
    (launch : ∀ data ops, d.start = some (data,ops) → inv data ∧ path data = [])
    (one : ∀ fresh x job y ops, d.next fresh x job = some (y,ops) → inv x →
      inv y ∧ path y = path x ++ [mark job]) :
    inv t.data ∧ path t.data = jobs.map mark := by
  obtain ⟨ops,origin⟩ := (sent h.start).1
  obtain ⟨ok,initial⟩ := launch _ ops origin
  have steps := h.steps
  clear h ops origin
  suffices inv t.data ∧ path t.data = path s.data ++ jobs.map mark by
    rw [initial,List.nil_append] at this
    exact this
  clear initial
  induction steps with
  | idle => exact ⟨ok,(List.append_nil _).symm⟩
  | @next w v u j js history _ sendJob _ ih =>
    obtain ⟨ops,next⟩ := (sent sendJob).1
    obtain ⟨more,pathStep⟩ := one w.tasks.fresh w.data j v.data ops next ok
    obtain ⟨done,whole⟩ := ih more
    refine ⟨done,?_⟩
    rw [whole,pathStep,List.append_assoc,List.map_cons]
    rfl

end JsProof.Test262.AsyncEdge
