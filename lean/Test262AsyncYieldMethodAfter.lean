import Test262AsyncYieldMethodBefore

/-!
Normalize an arbitrary expected tuple through the actual observer and any downstream adoption reaction. A nullish throw method yields a caught TypeError before the comparison. The array route has no comparison and calls $DONE directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
def decision (p : Program) : Async.Outcome :=
  if observations p.form = p.expected then unit else .rejected (.testError 0)

def observed (f : Form) (result : Async.Outcome) : Batch :=
  let data := (checkpoint f).data
  if f = .emptyArray then report data 1 []
  else some ({data with compared := some (observations f)},[.settle (checkSlot f) result])

def after (f : Form) (r : Async.Outcome) : Option World :=
  let s := checkpoint f
  let step : Batch := do
    let (t,ops) ← observed f r
    return ({t with path := s.data.path ++ [(checkpointJob f).1]},ops)
  AsyncEdge.send (AsyncEdge.pop s).tasks step

theorem observation (p : Program) :
    dispatch p (checkpoint p.form).tasks.fresh (checkpoint p.form).data (checkpointJob p.form) =
      observed p.form (decision p) := by
  obtain ⟨f,e⟩ := p
  cases f with
  | caught op => cases op <;> rfl
  | _ => rfl

theorem next_job (p : Program) :
    (driver p).engine.handle ((driver p).engine.pop (checkpoint p.form)) (checkpointJob p.form) =
      after p.form (decision p) := by
  change AsyncEdge.send (AsyncEdge.pop (checkpoint p.form)).tasks
    (handle p (checkpoint p.form).tasks.fresh (checkpoint p.form).data
      (checkpointJob p.form)) = _
  rw [handle,observation]
  rfl

def suffixRun (f : Form) (r : Async.Outcome) : Option World := do
  (driver ⟨f,[]⟩).engine.run (← after f r) (following f).length

set_option maxHeartbeats 550000 in
theorem run_exact (p : Program) :
    (driver p).run (budget p.form) = suffixRun p.form (decision p) := by
  rw [independent]
  have q : (driver p).engine.queue (checkpoint p.form) = [checkpointJob p.form] :=
    (beforeCheck p.form).1
  rw [Reactions.Engine.next q,next_job]
  unfold decision
  split <;> obtain ⟨f,e⟩ := p <;> cases f with
  | caught op => cases op <;> rfl
  | _ => rfl

def finalData (f : Form) (v : Async.Value) : State :=
  {heap := finalHeap f,replies := results f,path := history f,
   compared := if f = .emptyArray then none else some (observations f),
   reports := if f = .emptyArray then [[]] else [[v]]}

def outcome (p : Program) : Async.Value :=
  if observations p.form = p.expected then undef else .testError 0

theorem good (f : Form) :
    AsyncPrefix.Summary (finalData f undef) (suffixRun f unit) := by
  cases f with
  | caught op => cases op <;> exact ⟨_,rfl,rfl,rfl,rfl⟩
  | _ => exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem bad (f : Form) :
    AsyncPrefix.Summary (finalData f (.testError 0)) (suffixRun f (.rejected (.testError 0))) := by
  cases f with
  | caught op => cases op <;> exact ⟨_,rfl,rfl,rfl,rfl⟩
  | _ => exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem summary (p : Program) :
    AsyncPrefix.Summary (finalData p.form (outcome p)) ((driver p).run (budget p.form)) := by
  rw [run_exact]
  unfold outcome decision
  split
  · exact good p.form
  · exact bad p.form

end JsProof.Test262.AsyncYieldMethod
