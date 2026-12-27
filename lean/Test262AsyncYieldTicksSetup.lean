import Test262AsyncYieldTicksGetter

/-!
Issue the timer chain and allocate disjoint native promises in source order. A promise used by Await has a single resumption reaction. The response object identities are separate from the objects used for property access.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldTicks
def undef : Async.Value := .scalar .undef
def num (n : Nat) : Async.Value := .scalar (.number (.ofNat n))

inductive Ending where
  | fallThrough | bare | undefined | voidZero
  deriving DecidableEq

def Ending.expression : Ending → Option Async.Value
  | .fallThrough | .bare => none
  | .undefined | .voidZero => some undef

inductive Await where
  | explicit (request packet : Nat)
  | initial (base : Nat) (delegate : Bool)
  | argument (base : Nat) (delegate : Bool)
  | missing (base : Nat)
  deriving DecidableEq

inductive Task where
  | tick (slot : Nat) (label : Tag)
  | observer (packet derived : Nat) (label : Tag)
  | resume (action : Await)
  | compare (slot : Nat)
  | notify (slot : Nat)
  deriving DecidableEq

structure Reply where
  payload : Async.Value
  done : Bool
  deriving DecidableEq

structure Pending where
  request : Nat
  value : Async.Value

structure State where
  heap : Store := specimen []
  pending : Option Pending := none
  replies : List Reply := []
  compared : Option (List Tag) := none
  done : List Async.Value := []
  path : List Task := []

abbrev Job := Async.Job Task
abbrev Ops := List (AsyncEdge.Op Task)
abbrev Batch := Option (State × Ops)
abbrev Driver := AsyncEdge.Driver Task State
abbrev World := AsyncEdge.World Task State

def complete (v : Async.Value) : Reply := ⟨v,true⟩
def packet (i : Nat) : Async.Value := .object (10+i)

def settle (id : Nat) (v : Async.Value) : AsyncEdge.Op Task := .settle id (.fulfilled v)

def suspend (fresh : Nat) (action : Await) (x : Async.Value) (s : State) : Batch := do
  let h ← prepare s.heap x
  return ({s with heap := h},[.alloc,settle fresh x,.on fresh (.resume action)])

def timer (f : Form) : Ops :=
  let prelude := [.alloc,settle 0 (num 0),
    .alloc,.on 0 (.tick 1 .tick1),.alloc,.on 1 (.tick 2 .tick2)]
  match f with
  | .delegated => prelude ++
    [.alloc,.on 2 (.tick 3 .tick3),.alloc,.on 3 (.compare 4),.alloc,.on 4 (.notify 5)]
  | _ => prelude ++ [.alloc,.on 2 (.compare 3),.alloc,.on 3 (.notify 4)]

/-- All four callers see promises. In the first two forms completion
settles the request before subscribing to it. The expression forms
subscribe while pending, even though their operand is undefined. -/
def ending (base id : Nat) (name : Tag) (e : Ending) (s : State) : Batch := do
  match e.expression with
  | none =>
    pure ({s with replies := s.replies ++ [complete undef]},
      [.alloc,settle base (packet id),.alloc,.on base (.observer id (base+1) name)])
  | some v =>
    let (st,ops) ← suspend (base+1) (.explicit base id) v s
    pure (st,[.alloc] ++ ops ++ [.alloc,.on base (.observer id (base+2) name)])

def four : Batch := do
  let (s,a) ← ending 5 0 .g1 .fallThrough {}
  let (s,b) ← ending 7 1 .g2 .bare s
  let (s,c) ← ending 9 2 .g3 .undefined s
  let (s,d) ← ending 12 3 .g4 .voidZero s
  return (s,a ++ b ++ c ++ d)

def operand (delegate : Bool) : Async.Value :=
  if delegate then .object 2 else num 123

/-- Start next synchronously, await the operand and enqueue a second
request while the body is still executing. The second request is inert
until the result of the first one has been delivered. -/
def interrupt (base : Nat) (delegate : Bool) : Batch := do
  let (st,ops) ← suspend (base+1) (.initial base delegate) (operand delegate)
    {heap := emit (specimen []) .start}
  return ({st with pending := some ⟨base+2,.object 0⟩},[.alloc] ++ ops ++ [.alloc])

def initial : Form → Batch
  | .endings => four
  | .plain => interrupt 5 false
  | .delegated => interrupt 6 true

def launch (form : Form) : Batch := do
  let (st,ops) ← initial form
  return (st,timer form ++ ops)

theorem bare_step (base id : Nat) (name : Tag) (s : State) :
    ending base id name .bare s = ending base id name .fallThrough s := rfl

theorem explicit_step (base id : Nat) (name : Tag) (s : State) :
    ending base id name .undefined s = ending base id name .voidZero s := rfl

theorem before_tick (base : Nat) (delegate : Bool) :
    (interrupt base delegate).map (fun out => out.1.heap.extra) = some [.start] := by
  cases delegate <;> rfl

end JsProof.Test262.AsyncYieldTicks
