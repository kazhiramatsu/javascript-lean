import Test262AsyncYieldFlowSyntax

/-!
ECMA-262 (2025) §§27.2.2.2, 27.5.3.7 and 27.6.3.8. Separate the source expression's Await from Yield's Await. A delegate awaits the result record and processes done before yielding any value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldFlow
/-- In this profile next() always supplies undefined. A second request
can continue the generator in the very job that delivers the first
yield. Only another explicit Await appends a reaction. -/
inductive After where
  | hold | finish | repeatYield
  deriving DecidableEq

inductive Await where
  | operand (request : Nat)
  | yieldValue (request : Nat) (after : After)
  | emptyDelegate (request : Nat)
  deriving DecidableEq

inductive Task where
  | assimilate (promise : Nat) (value : Async.Value)
  | resume (action : Await)
  | inspect (request : Nat) (client : Client)
  | notify (request : Nat) (last : Bool)

inductive Event where
  | thenCall | operand | yieldValue (request : Nat) | delegate
  | inspect (request : Nat) | notify (request : Nat)
  deriving DecidableEq, Lean.ToExpr

abbrev Job := Async.Job Task
abbrev Ops := List (AsyncEdge.Op Task)

def mark : Job → Event
  | (.assimilate _ _,_) => .thenCall
  | (.resume (.operand _),_) => .operand
  | (.resume (.yieldValue i _),_) => .yieldValue i
  | (.resume (.emptyDelegate _),_) => .delegate
  | (.inspect i _,_) => .inspect i
  | (.notify i _,_) => .notify i

structure Log where
  delivered : List Reply := []
  observed : List Reply := []
  done : List Async.Value := []
  suspended : List Nat := []
  path : List Event := []

abbrev Driver := AsyncEdge.Driver Task Log
abbrev World := AsyncEdge.World Task Log
abbrev Batch := Option (Log × Ops)

def request (i : Nat) := 3*i
def result (i : Nat) : Async.Value := .object (8+i)
def innerResult : Async.Value := .object 2

/-- Reserve the request and both derived promises. No user code runs
between client attachment and the last request in the initial script.
The numbers used for preallocation cannot escape. -/
def subscriptions : Nat → List Client → Ops
  | _, [] => []
  | i, c :: cs =>
    let req := request i
    [.alloc,.alloc,.alloc,.on req (.inspect i c),.on (req+1) (.notify i c.last)] ++
      subscriptions (i+1) cs

def immediate (fresh : Nat) (v : Async.Value) (action : Await) : Ops :=
  [.alloc,.settle fresh (.fulfilled v),.on fresh (.resume action)]

/-- NewPromiseResolveThenableJob is encoded by one private, already
fulfilled scheduling token at fresh+1. This token cannot be observed
as a user promise. The public operand is pending at fresh until the
deferred call invokes its first resolver with v. -/
def deferred (fresh : Nat) (v : Async.Value) (action : Await) : Ops :=
  [.alloc,.on fresh (.resume action),.alloc,.settle (fresh+1) (.fulfilled undef),
   .on (fresh+1) (.assimilate fresh v)]

def begin (fresh : Nat) : Body → Ops
  | .awaiting .thenable v => deferred fresh (.scalar v) (.operand 0)
  | .awaiting .promise v | .awaiting .literal v =>
    immediate fresh (.scalar v) (.operand 0)
  | .nested v => immediate fresh (.scalar v) (.yieldValue 0 .repeatYield)
  | .pair v => immediate fresh undef (.yieldValue 0 .finish) ++
    immediate (fresh+1) (.scalar v) (.yieldValue 2 .finish)
  | .line _ => immediate fresh undef (.yieldValue 0 .finish)
  | .delegate => immediate fresh innerResult (.emptyDelegate 0)
  | .expose r => deferred fresh r.value (.yieldValue 0 .hold)

def start (p : Program) : Batch := do
  guard (p.clients.length == (replies p.body).length)
  return ({},subscriptions 0 p.clients ++ begin (request p.clients.length) p.body)

def settled (i : Nat) : Ops := [.settle (request i) (.fulfilled (result i))]

/-- Each response slot must be assigned once in the source order.
These checks cut off unsupported layouts such as overtaking between
two generators with different delays. -/
def complete (fresh : Nat) (st : Log) (i : Nat) (v : Async.Value) (after : After) : Batch := do
  guard (st.delivered.length == i)
  let ds := st.delivered ++ [yields v]
  match after with
  | .hold =>
    pure ({st with delivered := ds, suspended := st.suspended ++ [i]},settled i)
  | .finish =>
    pure ({st with delivered := ds ++ [endReply]},settled i ++ settled (i+1))
  | .repeatYield =>
    pure ({st with delivered := ds},settled i ++
      immediate fresh undef (.yieldValue (i+1) .finish))

def advance (fresh : Nat) (st : Log) (action : Await) (v : Async.Value) : Batch := do
  match action with
  | .operand i => pure (st,immediate fresh v (.yieldValue i .finish))
  | .yieldValue i after => complete fresh st i v after
  | .emptyDelegate i =>
    guard (decide (v = innerResult) && st.delivered.length == i)
    pure ({st with delivered := st.delivered ++ [endReply]},settled i)

end JsProof.Test262.AsyncYieldFlow
