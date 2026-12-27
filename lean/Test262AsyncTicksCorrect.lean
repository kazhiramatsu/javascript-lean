import Test262AsyncTicksTrace

/-!
A successful judgment carries both real observer results and the exact
order of queue jobs. The fuel of the source certificate does not occur
in the definition of Passes.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncTicks
open Reactions

structure Execution (p : Program) (s : World) (jobs : List Job)
    (t : World) : Prop where
  start : launch p = some s
  steps : Runs (engine p) s jobs t
  accepted : t.valid p

def Program.Passes (p : Program) : Prop :=
  ∃ s jobs t, Execution p s jobs t

variable {p : Program} {s t u : World} {jobs : List Job}

theorem Program.sound {n : Nat} (h : p.run n = some t) :
    ∃ first history, launch p = some first ∧ Runs (engine p) first history t ∧
      history.length ≤ n := by
  unfold Program.run at h
  obtain ⟨first,start,h⟩ := bind_some h
  obtain ⟨log,steps,budget⟩ := Engine.sound h
  exact ⟨first,log,start,steps,budget⟩

theorem Program.checked (h : p.check = true) : p.Passes := by
  unfold Program.check at h
  cases eval : p.run (p.ticks.length + 6) with
  | none => rw [eval] at h; cases h
  | some t =>
    rw [eval,Option.any_some] at h
    obtain ⟨first,log,start,steps,_⟩ := Program.sound eval
    exact ⟨first,log,t,start,steps,of_decide_eq_true h⟩

theorem Execution.deterministic {first : World} {other : List Job}
    (x : Execution p s jobs t) (y : Execution p first other u) :
    s = first ∧ jobs = other ∧ t = u := by
  have eq := Option.some.inj (x.start.symm.trans y.start)
  subst first
  exact ⟨rfl,x.steps.deterministic y.steps⟩

theorem Execution.replay (h : Execution p s jobs t) (n : Nat) :
    p.run n = some t ↔ jobs.length ≤ n := by
  unfold Program.run
  rw [h.start]
  constructor
  · intro eval
    exact (h.steps.budget n).mp ⟨t,eval⟩
  · intro le
    obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le le
    exact h.steps.replay extra

theorem Program.refute {n : Nat} (h : p.run n = some t)
    (bad : ¬ t.valid p) : ¬ p.Passes := by
  rintro ⟨first,log,last,ok⟩
  obtain ⟨other,history,start,steps,_⟩ := Program.sound h
  have eq := Option.some.inj (start.symm.trans ok.start)
  subst other
  have final := (steps.deterministic ok.steps).2
  subst last
  exact bad ok.accepted

theorem silent_suffix {α : Type} (a b : List α) (h : a ++ b = a) : b = [] := by
  induction a with
  | nil => exact h
  | cons x xs ih => exact ih (List.cons.inj h).2

structure Post (p : Program) (s : World) (jobs : List Job) (t : World) : Prop where
  execution : Execution p s jobs t
  terminalPhase : t.cursor.phase = terminal p.hook
  work : t.cursor.trace.filterMap Mark.worker = (terminal p.hook).path p
  ticks : t.cursor.trace.filterMap Mark.clock = p.ticks
  snapshot : t.cursor.observed = some p.expected
  unchanged : ∃ left right, t.cursor.trace = left ++ right ∧
    left.filterMap (Mark.text p) = p.expected ∧ left.filterMap Mark.clock = p.ticks ∧
    right.filterMap (Mark.text p) = []
  actual : t.cursor.actual p = p.expected
  notified : t.cursor.reports = [Async.undef]
  quiescent : t.tasks.queue = [] ∧ t.tasks.unhandled = []
  fifo : ∃ added, jobs = s.tasks.queue ++ added ∧ Async.Change s.tasks t.tasks added
  replay : ∀ n, p.run n = some t ↔ jobs.length ≤ n

theorem Execution.effects (h : Execution p s jobs t) : Post p s jobs t := by
  obtain ⟨phase,snapshot,final,notified,empty,handled⟩ := h.accepted
  obtain ⟨order,clock,inspected⟩ := followed h.steps (launched h.start)
  rw [phase] at order
  rw [empty,List.append_nil] at clock
  refine ⟨h,phase,order,clock,snapshot,?_,final,notified,⟨h.steps.empty,handled⟩,
    queue h.steps,h.replay⟩
  obtain ⟨left,right,trace,actual,ticks⟩ := inspected _ snapshot
  refine ⟨left,right,trace,actual,ticks,?_⟩
  rw [Cursor.actual,trace,List.filterMap_append,actual] at final
  exact silent_suffix _ _ final

theorem Program.postcondition (ok : p.Passes) :
    ∃ first history last, Post p first history last := by
  obtain ⟨first,history,last,exec⟩ := ok
  exact ⟨first,history,last,exec.effects⟩

theorem Post.inherited {label} (h : Post p s jobs t) (hh : p.hook = .inherited label) :
    t.cursor.trace.filterMap Mark.worker =
      match p.mode with
      | .direct => [.before,.body,.finished]
      | .wrapped => [.before,.lookup .result (.inherited label),.body,
          .lookup .result (.inherited label),.finished]
      | .sync => [.before,.lookup .payload (.inherited label),.lookup .result (.inherited label),
          .unwrap false,.body,.lookup .result (.inherited label),.unwrap true,.finished] := by
  rw [h.work]
  cases p with
  | mk expected ticks mode hook before during after =>
    change hook = .inherited label at hh
    subst hook
    cases mode <;> rfl

theorem Post.own {label} (h : Post p s jobs t) (hh : p.hook = .ownThrow label)
    (sync : p.mode = .sync) :
    t.cursor.trace.filterMap Mark.worker =
      [.before,.lookup .payload .throws,.close,.lookup .result .intrinsic,.rejected,.caught] := by
  rw [h.work]
  cases p with
  | mk expected ticks mode hook before during after =>
    change hook = .ownThrow label at hh
    change mode = .sync at sync
    subst hook mode
    rfl

end JsProof.Test262.AsyncTicks
