import Test262AsyncYieldIdentifierClients

/-!
Asynchronous request queue. Reserving non-escaping Promise slots ahead of their use is justified by the absence of user code between calls. Reactions cannot execute until the final synchronous count assertion returns.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldIdentifier
inductive Task where
  | resume (slot : Nat)
  | observe (slot derived : Nat) (q : Check)
  | report (derived : Nat)

inductive Event where
  | resume (slot : Nat)
  | observe (slot : Nat)
  | report
  deriving DecidableEq

abbrev Job := Async.Job Task
abbrev Ops := List (AsyncEdge.Op Task)

def mark : Job → Event
  | (.resume i,_) => .resume i
  | (.observe i _ _,_) => .observe i
  | (.report _,_) => .report

structure State where
  here : Cursor
  remaining : List Request
  emitted : List Reply := []
  accepted : List Nat := []
  done : List Async.Value := []
  path : List Event := []

abbrev Batch := Option (State × Ops)
abbrev Driver := AsyncEdge.Driver Task State
abbrev World := AsyncEdge.World Task State

def packet (slot : Nat) : Async.Value := .object (slot+1)

/-- The last promise gets an observer and a corresponding $DONE
reaction. The simple body's first observer has no rejection handler,
so a mismatch leaves an unhandled rejection even if $DONE succeeds. -/
def registration (p : Program) : Ops :=
  match p.first with
  | some check =>
    [.alloc,.alloc,.alloc,.alloc,.alloc,.on 0 (.observe 0 2 check),
     .on 1 (.observe 1 3 p.last),.on 3 (.report 4)]
  | none =>
    [.alloc,.alloc,.alloc,.alloc,.alloc,.alloc,.alloc,
     .on 4 (.observe 4 5 p.last),.on 5 (.report 6)]

/-- Start the next queued request and suspend at Await. The returned
value of an explicit return also needs Await. The only object operand is
the outer plain data object with no then property or inherited then. -/
def beginRequest (fresh : Nat) (st : State) : Batch := do
  match st.remaining with
  | [] => pure (st,[])
  | arg :: more =>
    let (c,r) ← pull st.here arg
    pure ({st with here := c,remaining := more,emitted := st.emitted ++ [r]},
      [.alloc,.settle fresh (.fulfilled r.value),.on fresh (.resume st.emitted.length)])

def initial (p : Program) : State := ⟨p.body.initial,p.body.inputs,[],[],[],[]⟩

def launch (p : Program) : Batch := do
  let fresh := if p.first.isSome then 5 else 7
  let (st,ops) ← beginRequest fresh (initial p)
  guard (p.valid && decide (st.here.count = p.calls))
  return (st,registration p ++ ops)

/-- Completing the current request schedules its observer before
starting a new Await from a queued request in the same job. -/
def resume (fresh : Nat) (st : State) (slot : Nat) (v : Async.Value) : Batch := do
  let reply ← atIndex slot st.emitted
  guard (st.emitted.length == slot+1 && reply.value.same v)
  let (out,ops) ← beginRequest fresh st
  return (out,.settle slot (.fulfilled (packet slot)) :: ops)

def observe (st : State) (slot derived : Nat) (q : Check) (v : Async.Value) : Batch := do
  guard (v.same (packet slot))
  if inspect st.here st.emitted slot q then
    pure ({st with accepted := st.accepted ++ [slot]},[.settle derived (.fulfilled undef)])
  else
    pure (st,[.settle derived (.rejected (.testError slot))])

def report (st : State) (derived : Nat) (v : Async.Value) : Batch :=
  some ({st with done := st.done ++ [v]},[.settle derived (.fulfilled undef)])

def dispatch (fresh : Nat) (st : State) : Job → Batch
  | (.resume i,.fulfilled v) => resume fresh st i v
  | (.observe i d q,.fulfilled v) => observe st i d q v
  | (.report d,.fulfilled v) | (.report d,.rejected v) => report st d v
  | _ => none

def handle (fresh : Nat) (st : State) (job : Job) : Batch := do
  let (t,ops) ← dispatch fresh st job
  return ({t with path := st.path ++ [mark job]},ops)

def order : Body → List Event
  | .simple _ => [.resume 0,.observe 0,.resume 1,.observe 1,.report]
  | .copies _ => [.resume 0,.resume 1,.resume 2,.resume 3,.resume 4,.observe 4,.report]

def clients : Body → List Nat
  | .simple _ => [0,1]
  | .copies _ => [4]

def accepted (p : Program) (st : State) : Bool :=
  st.remaining.isEmpty &&
  decide (st.done = [undef] ∧ st.accepted = clients p.body ∧ st.path = order p.body)

def driver (p : Program) : Driver := ⟨launch p,handle,accepted p⟩

def budget (p : Program) := (order p.body).length

abbrev Executed (p : Program) (s : World) (jobs : List Job) (t : World) :=
  AsyncEdge.Execution (driver p) s jobs t

end JsProof.Test262.AsyncYieldIdentifier
