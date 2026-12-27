import Test262AsyncYieldTicksBefore

/-!
Normalize the comparison and its final reaction for an arbitrary expected array. An incorrect expected order still produces exactly one $DONE call, carrying the assertion failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldTicks
def verdict (e actual : List Values.Text) : Async.Outcome :=
  if actual = e then .fulfilled undef else .rejected (.testError 0)

def compareResult (f : Form) (r : Async.Outcome) : Option World :=
  let s := checkpoint f
  let t : State := {s.data with
    compared := some s.data.heap.extra
    path := s.data.path ++ [.compare (slot f)]}
  AsyncEdge.send (AsyncEdge.pop s).tasks (some (t,[.settle (slot f) r]))

theorem compare_step (p : Program) :
    (driver p).engine.handle ((driver p).engine.pop (checkpoint p.form)) (compareJob p.form) =
      compareResult p.form (verdict p.expected ((labels p.form).map Tag.text)) := by
  rw [← (before_comparison p.form).2.1]
  rfl

/-- Only the final reaction remains after the comparison. It does not
read the expected array. -/
def suffixRun (f : Form) (r : Async.Outcome) : Option World := do
  (driver ⟨f,[]⟩).engine.run (← compareResult f r) 1

theorem run_exact (p : Program) :
    (driver p).run (budget p.form) =
      suffixRun p.form (verdict p.expected ((labels p.form).map Tag.text)) := by
  rw [independent]
  have q : (driver p).engine.queue (checkpoint p.form) = [compareJob p.form] :=
    (before_comparison p.form).1
  rw [Reactions.Engine.next q 1,compare_step]
  unfold verdict
  split <;> obtain ⟨f,e⟩ := p <;> cases f <;> rfl

def finalData (f : Form) (report : Async.Value) : State :=
  {heap := specimen (labels f),replies := replies f,compared := some (labels f),
   done := [report],path := history f}

def outcome (p : Program) : Async.Value :=
  if (labels p.form).map Tag.text = p.expected then undef else .testError 0

def Summary (s : State) (w : Option World) : Prop :=
  ∃ t, w = some t ∧ t.data = s ∧ t.tasks.queue = [] ∧ t.tasks.unhandled = []

theorem good (f : Form) :
    Summary (finalData f undef) (suffixRun f (.fulfilled undef)) := by
  cases f <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem bad (f : Form) :
    Summary (finalData f (.testError 0)) (suffixRun f (.rejected (.testError 0))) := by
  cases f <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem summary (p : Program) :
    Summary (finalData p.form (outcome p)) ((driver p).run (budget p.form)) := by
  rw [run_exact]
  unfold outcome verdict
  split
  · exact good p.form
  · exact bad p.form

end JsProof.Test262.AsyncYieldTicks
