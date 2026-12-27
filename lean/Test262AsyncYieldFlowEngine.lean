import Test262AsyncYieldFlowSchedule

/-!
Program reactions and event-order certificates. A mismatch rejects the derived promise. Its existing rejection handler reports failure even when another client finishes later.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldFlow
def replyAt : Nat → List Reply → Option Reply
  | _, [] => none
  | 0, x :: _ => some x
  | n+1, _ :: xs => replyAt n xs

def inspect (st : Log) (i : Nat) (c : Client) (v : Async.Value) : Batch := do
  guard (decide (v = result i) && st.observed.length == i)
  let r ← replyAt i st.delivered
  let outcome := if c.expect.agrees r then Async.Outcome.fulfilled undef
    else .rejected (.testError i)
  return ({st with observed := st.observed ++ [r]},[.settle (request i+1) outcome])

/-- Every next() client supplies the rejection callback $DONE.
Only the last client also invokes $DONE for a normal completion.
A mismatched assertion therefore cannot be hidden by later success. -/
def notification (_i : Nat) (last : Bool) (r : Async.Outcome) : List Async.Value :=
  match r with
  | .rejected e => [e]
  | .fulfilled v => if last then [v] else []

def dispatch (fresh : Nat) (st : Log) : Job → Batch
  | (.assimilate id v,.fulfilled (.scalar .undef)) =>
    some (st,[.settle id (.fulfilled v)])
  | (.resume action,.fulfilled v) => advance fresh st action v
  | (.inspect i c,.fulfilled v) => inspect st i c v
  | (.notify i last,r) =>
    some ({st with done := st.done ++ notification i last r},
      [.settle (request i+2) (.fulfilled undef)])
  | _ => none

def handle (fresh : Nat) (st : Log) (j : Job) : Batch := do
  let (next,ops) ← dispatch fresh st j
  return ({next with path := st.path ++ [mark j]},ops)

def reportPair : List Event := [.inspect 0,.inspect 1,.notify 0,.notify 1]

/-- Schedule prediction, independent of the executor. The continuation
for nested yield is appended after check 0 but before notify 0. Both
parallel yields are queued before any client can observe a result. -/
def order : Body → List Event
  | .awaiting .thenable _ => [.thenCall,.operand,.yieldValue 0] ++ reportPair
  | .awaiting _ _ => [.operand,.yieldValue 0] ++ reportPair
  | .nested _ => [.yieldValue 0,.inspect 0,.yieldValue 1,.notify 0,
    .inspect 1,.inspect 2,.notify 1,.notify 2]
  | .pair _ => [.yieldValue 0,.yieldValue 2,.inspect 0,.inspect 1,.inspect 2,
    .inspect 3,.notify 0,.notify 1,.notify 2,.notify 3]
  | .line _ => [.yieldValue 0] ++ reportPair
  | .delegate => [.delegate,.inspect 0,.notify 0]
  | .expose _ => [.thenCall,.yieldValue 0,.inspect 0,.notify 0]

def suspended : Body → List Nat
  | .expose _ => [0]
  | _ => []

def accepts (b : Body) (s : Log) : Bool :=
  decide (s.done = [undef] ∧ s.delivered = replies b ∧ s.observed = replies b ∧
    s.suspended = suspended b ∧ s.path = order b)

def driver (p : Program) : Driver := ⟨start p,handle,accepts p.body⟩

def check (ctor : Bool) (p : Program) : Bool :=
  decide (helper p.body = ctor) && (driver p).check (budget p)

theorem errors_delivered (i : Nat) (last : Bool) :
    notification i last (.rejected (.testError i)) = [.testError i] := rfl

theorem cannot_hide (i : Nat) (last : Bool) (before after : List Async.Value) :
    before ++ notification i last (.rejected (.testError i)) ++ after ≠ [undef] := by
  rw [errors_delivered]
  cases before with
  | nil => intro bad; cases bad
  | cons x xs =>
    intro bad
    obtain ⟨_,tail⟩ := List.cons.inj bad
    cases xs <;> cases tail

theorem order_length (b : Body) : (order b).length = waits b + 2*(replies b).length := by
  cases b with
  | awaiting how => cases how <;> rfl
  | _ => rfl

end JsProof.Test262.AsyncYieldFlow
