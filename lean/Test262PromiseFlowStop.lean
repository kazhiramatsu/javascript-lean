import Test262PromiseFlowClose

/-!
Single-pull abrupt paths. The shared IteratorStepValue model supplies control flow and the done flag. The item itself is opaque there. Then paths reserve a second, pending native promise and use its own throwing property or method. A custom static resolver throwing a text literal reports it to a user reject function. A native rejected result instead enters the host rejection tracker.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow
open AsyncPromiseIter (Op Ledger)

def operand : Cause → AsyncPromiseIter.Scalar
  | .text _ => .undef
  | _ => .null

def Stage.first : Stage → Except AsyncPromiseIter.Failure AsyncPromiseIter.ResultObject
  | .done val => (AsyncPromiseIter.Next.badDone val).advance
  | .value => (AsyncPromiseIter.Next.badValue false).advance
  | .complete => .ok ⟨.ok true,.value .undef⟩
  | .resolve e => .ok ⟨.ok false,.value (operand e)⟩
  | .thenRead | .thenCall => .ok ⟨.ok false,.value .undef⟩

def fieldTrace : AsyncPromiseIter.Trace → Trace
  | [] => []
  | .doneGet :: t => .done :: fieldTrace t
  | .valueGet :: t => .value :: fieldTrace t
  | _ :: t => fieldTrace t

structure Attempt where
  why : Cause
  done : Bool
  effects : Trace
  deriving Repr

def Stage.attempt (s : Stage) : Attempt :=
  let first := AsyncPromiseIter.stepValue s.first
  let trace := fieldTrace first.effects
  match first.result with
  | .abrupt _ => ⟨.saved,first.finished,trace⟩
  | .exhausted => ⟨.testError,first.finished,trace ++ [.capabilityResolve]⟩
  | .more _ =>
    match s with
    | .resolve e => ⟨e,first.finished,trace ++ [.resolve 0]⟩
    | .thenRead => ⟨.testError,first.finished,trace ++ [.resolve 0,.getThen 0]⟩
    | _ => ⟨.testError,first.finished,trace ++ [.resolve 0,.getThen 0,.thenCall 0]⟩

def Stage.live : Stage → Bool
  | .done _ | .value | .complete => false
  | _ => true

theorem Stage.done_bit (s : Stage) :
    s.attempt.done = (AsyncPromiseIter.stepValue s.first).finished ∧
    s.attempt.done = !s.live := by
  cases s <;> exact ⟨rfl,rfl⟩

theorem done_short_circuit (v : AsyncPromiseIter.Guarded) :
    (Stage.done v).attempt = ⟨.saved,true,[.done]⟩ := rfl

theorem exhausted_capability :
    Stage.complete.attempt = ⟨.testError,true,[.done,.capabilityResolve]⟩ := rfl

theorem then_read_precedence :
    Stage.thenRead.attempt = ⟨.testError,false,[.done,.value,.resolve 0,.getThen 0]⟩ := rfl

def Stage.custom : Stage → Bool
  | .resolve (.text _) => true
  | _ => false

def Stage.reserve : Stage → Ledger
  | .thenRead | .thenCall => ({} : Ledger).alloc.alloc
  | _ => ({} : Ledger).alloc

theorem Stage.allocated (s : Stage) :
    s.reserve.lookup 0 = some (.pending []) ∧ s.reserve.queue = [] ∧ s.reserve.unhandled = [] := by
  cases s <;> exact ⟨rfl,rfl,rfl⟩

def Stop.recover (s : Stop) := close s.stage.attempt.done s.cleanup (.thrown s.stage.attempt.why)

theorem Stop.preserved (s : Stop) :
    s.recover.1 = .thrown s.stage.attempt.why ∧
    s.recover.2 = if s.stage.live then s.cleanup.inner.2 else [] := by
  unfold recover
  rw [preserve_throw,s.stage.done_bit.2]
  cases s.stage.live <;> exact ⟨rfl,rfl⟩

theorem Stop.closes_iff (s : Stop) : s.recover.2 ≠ [] ↔ s.stage.live = true := by
  unfold recover
  rw [Ne,empty_close_iff,s.stage.done_bit.2]
  cases s.stage.live <;> decide

def Stop.before (s : Stop) : Trace :=
  [.construct,.getResolve,.acquire,.step] ++ effective s.countNext .next ++
    s.stage.attempt.effects ++ [.poison s.stage.attempt.why]

def Stop.run (s : Stop) : Option Report := do
  let (.thrown e,closed) := s.recover | none
  let trace := s.before ++ closed ++ [.capabilityReject e]
  if s.stage.custom then
    return {trace := trace ++ [.write .reject,.returned]}
  let world ← s.stage.reserve.settle 0 (.rejected e.value)
  return {trace := trace ++ [.returned],native := true,world := world}

theorem Stop.normal_form (s : Stop) :
    let why := s.stage.attempt.why
    let effects := s.before ++ (if s.stage.live then s.cleanup.inner.2 else []) ++
      [.capabilityReject why]
    s.run = if s.stage.custom then
      some {trace := effects ++ [.write .reject,.returned]}
    else
      some {trace := effects ++ [.returned],native := true,world := s.stage.reserve.notify 0 [] (.rejected why.value)} := by
  have recov : s.recover = (.thrown s.stage.attempt.why,
      if s.stage.live then s.cleanup.inner.2 else []) :=
    Prod.ext s.preserved.1 s.preserved.2
  unfold run
  rw [recov]
  dsimp only
  cases s.stage.custom with
  | true => rfl
  | false =>
    rw [Async.State.settle_pending s.stage.allocated.1 _ rfl]
    rfl

end JsProof.Test262.PromiseFlow
