import Test262AsyncYieldTicksSetup

/-!
ES2025 AsyncGeneratorUnwrapYieldResumption and the missing-return-method step of YieldExpression. No condition on the expected order is applied before the actual compareArray reaction.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldTicks
def respond (s : State) (promise id : Nat) (r : Reply) : State × Ops :=
  ({s with replies := s.replies ++ [r]},[settle promise (packet id)])

def firstValue (s : State) (delegate : Bool) : Option (Store × Async.Value) := do
  if delegate then
    pure (← innerValue s.heap,undef)
  else pure (s.heap,num 123)

/-- The pending return is unwrapped before selecting the delegation
branch. This Await inspects the then property of the return argument. -/
def yieldStep (fresh : Nat) (s : State) (base : Nat) (delegate : Bool) (v : Async.Value) :
    Batch := do
  guard (v.same (operand delegate))
  let (h,value) ← firstValue s delegate
  let (st,commands) := respond {s with heap := h} base 0 ⟨value,false⟩
  let queued ← st.pending
  guard (queued.request == base+2)
  let (st,ops) ← suspend fresh (.argument base delegate) queued.value {st with pending := none}
  return (st,commands ++ ops)

/-- The direct case propagates the return completion. Delegation looks
up the return method first. Its getter logs the read and returns
undefined, so the missing-method branch performs a second Await. -/
def returning (fresh : Nat) (s : State) (base : Nat) (delegate : Bool) (v : Async.Value) :
    Batch := do
  if delegate then
    let h ← missingReturn s.heap
    suspend fresh (.missing base) v {s with heap := h}
  else pure (respond s (base+2) 1 (complete v))

def resume (fresh : Nat) (s : State) (v : Async.Value) : Await → Batch
  | .initial base d => yieldStep fresh s base d v
  | .argument base d => returning fresh s base d v
  | .missing base => some (respond s (base+2) 1 (complete v))
  | .explicit request id => some (respond s request id (complete v))

def push (s : State) (slot : Nat) (tag : Tag) : Batch :=
  let h := emit s.heap tag
  some ({s with heap := h},[settle slot (num h.extra.length)])

def assertion (s : State) (p : Program) (slot : Nat) : Batch :=
  let values := s.heap.extra
  let r := if values.map Tag.text = p.expected then Async.Outcome.fulfilled undef
    else .rejected (.testError 0)
  some ({s with compared := some values},[.settle slot r])

def notify (s : State) (slot : Nat) (v : Async.Value) : Batch :=
  some ({s with done := s.done ++ [v]},[settle slot undef])

def dispatch (p : Program) (fresh : Nat) (s : State) : Job → Batch
  | (.tick slot label,.fulfilled _) => push s slot label
  | (.observer id slot label,.fulfilled v) => do
    guard (v.same (packet id))
    push s slot label
  | (.resume action,.fulfilled v) => resume fresh s v action
  | (.compare slot,.fulfilled _) => assertion s p slot
  | (.notify slot,.fulfilled v) | (.notify slot,.rejected v) => notify s slot v
  | _ => none

def handle (p : Program) (fresh : Nat) (s : State) (j : Job) : Batch := do
  let (t,ops) ← dispatch p fresh s j
  return ({t with path := s.path ++ [j.1]},ops)

/-- The postcondition for success has no predicted tick sequence. The
comparison and Promise chain must actually have reached completion. -/
def accepts (s : State) : Bool :=
  s.pending.isNone && decide (s.done = [undef] ∧ s.compared = some s.heap.extra)

def driver (p : Program) : Driver := ⟨launch p.form,handle p,accepts⟩

abbrev Executed (p : Program) (s : World) (jobs : List Job) (t : World) :=
  AsyncEdge.Execution (driver p) s jobs t

theorem return_plain (fresh base : Nat) (s : State) (v : Async.Value) :
    returning fresh s base false v = some (respond s (base+2) 1 (complete v)) := rfl

theorem return_delegated (fresh base : Nat) (prior : List Tag) (s : State) :
    returning fresh {s with heap := specimen prior} base true (.object 0) =
      some ({s with heap := specimen (prior ++ [.getReturn,.getThen])},
        [.alloc,settle fresh (.object 0),.on fresh (.resume (.missing base))]) := by
  unfold returning
  dsimp only
  rw [returnLookup]
  change suspend fresh (.missing base) (.object 0)
    {s with heap := specimen (prior ++ [.getReturn])} = _
  unfold suspend
  dsimp only
  rw [firstLookup,List.append_assoc]
  rfl

end JsProof.Test262.AsyncYieldTicks
