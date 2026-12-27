import Test262AsyncInterleavedJobs

/-!
The monitor may only reject a transition. Erasing the projection
checks leaves the same native execution, with all adoption jobs still
present. The store frame theorem preserves previous settlements and
accounts for the entire concrete FIFO history.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Interleaved
def concrete (p : Program) : Reactions.Engine World Job :=
  ⟨fun w => w.tasks.queue,AsyncEdge.pop,fire p⟩

def traces : List Pulse → List Entry
  | [] => []
  | x::xs => emitted x ++ traces xs

def added (j : Job) : List Pulse :=
  match exposed j with
  | some x => generated x
  | none => []

def writes (j : Job) : List Entry :=
  match exposed j with
  | some x => emitted x
  | none => []

def valid (s : World) (j : Job) (t : World) : Bool :=
  decide (visible t.tasks.queue = visible s.tasks.queue ++ added j) &&
  decide (t.data.actual = s.data.actual ++ writes j)

def monitor (p : Program) (s : World) (j : Job) (t : World) : Bool :=
  match p.flavor with
  | .walk _ => valid s j t
  | _ => true

def handle (p : Program) (s : World) (j : Job) : Option World := do
  let t ← fire p s j
  guard (monitor p s j t)
  pure t

def instrumented (p : Program) : Reactions.Engine World Job :=
  ⟨fun w => w.tasks.queue,AsyncEdge.pop,handle p⟩

variable {p : Program} {s t : World} {j : Job} {js : List Job}

theorem handled (run : handle p s j = some t) :
    fire p s j = some t ∧ monitor p s j t = true := by
  rw [handle] at run
  obtain ⟨out,action,tail⟩ := AsyncEdge.bind_some run
  obtain ⟨_,allowed,last⟩ := AsyncEdge.bind_some tail
  cases last
  exact ⟨action,AsyncEdge.guard_true allowed⟩

theorem erase (run : Reactions.Runs (instrumented p) s js t) :
    Reactions.Runs (concrete p) s js t := by
  induction run with
  | idle empty => exact .idle empty
  | next first action _ ih => exact .next first (handled action).1 ih

theorem install_local (t : World) (a) :
    Async.Local t.tasks (appendAdoption t a).tasks := by
  cases a with
  | none => exact Async.Local.refl _
  | some pair =>
    obtain ⟨child,parent⟩ := pair
    exact ⟨[(.install child parent,success)],rfl,
      Async.Change.unchanged (Nat.le_refl _) (fun _ _ => rfl)⟩

theorem fire_local (run : fire p s j = some t) : Async.Local s.tasks t.tasks := by
  rw [fire] at run
  obtain ⟨command,_,run⟩ := AsyncEdge.bind_some run
  obtain ⟨v,done,last⟩ := AsyncEdge.bind_some run
  cases last
  exact (AsyncEdge.sent done).2.trans (install_local v command.adoption)

theorem retained (run : Reactions.Runs (concrete p) s js t) :
    ∃ more, js = s.tasks.queue ++ more ∧ Async.Change s.tasks t.tasks more := by
  refine Async.change_history (fun w : World => w.tasks) (fun _ => rfl) ?_ run
  intro w v event tail queue action
  have localStep := fire_local action
  change Async.Local {w.tasks with queue := w.tasks.queue.tail} v.tasks at localStep
  change w.tasks.queue = event::tail at queue
  rw [queue] at localStep
  exact localStep

end JsProof.Test262.Interleaved
