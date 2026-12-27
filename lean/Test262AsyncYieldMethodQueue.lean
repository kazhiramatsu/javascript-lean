import Test262AsyncYieldMethodArray
import Test262AsyncYieldMethodTransfer
import Test262AsyncEdgeComplete

/-!
Queue actions for Await of an ordinary record, unwrapping a return request, and forwarding a returned native Promise. Result records are disjoint from the internal objects used as payloads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldMethod
open GeneratorMeta (V num flag ascii key)

structure Program where
  form : Form
  expected : List V
  deriving Lean.ToExpr

inductive Task where
  | record (request id : Nat)
  | unwrapped (request : Nat)
  | explicit (request : Nat)
  | missing (request : Nat)
  | wrap | adapter
  | enter | passthrough
  | convert (target : Nat)
  | adopt (source target : Nat)
  | forward (target child : Nat)
  | check (target : Nat)
  | signal (target : Nat)
  | emptyDone
  deriving DecidableEq

inductive Reply where
  | item (value : V) (done : Bool)
  | failure (reason : V)
  deriving DecidableEq

structure State where
  heap : Store
  replies : List Reply := []
  compared : Option (List V) := none
  reports : List (List Async.Value) := []
  path : List Task := []

abbrev Job := Async.Job Task
abbrev Ops := List (AsyncEdge.Op Task)
abbrev Batch := Option (State × Ops)
abbrev Driver := AsyncEdge.Driver Task State
abbrev World := AsyncEdge.World Task State

def undef : Async.Value := .scalar .undef
def unit : Async.Outcome := .fulfilled undef
def native (v : V) : Option Async.Value :=
  match v with
  | .primitive d => some (.scalar d)
  | .object i => some (.object i)
  | .symbol _ => none

def packet (i : Nat) : Async.Value := .object (32+i)

def nextSlot : Nat → Ops → Nat
  | n,[] => n
  | n,.alloc :: more => nextSlot (n+1) more
  | n,_ :: more => nextSlot n more

def awaitValue (fresh : Nat) (v : Async.Value) (tag : Task) : Ops :=
  [.alloc,.settle fresh (.fulfilled v),.on fresh tag]

/-- This private token schedules NewPromiseResolveThenableJob. Only
the job can register the forwarding reaction on the returned Promise. -/
def adopt (fresh source target : Nat) : Ops :=
  awaitValue fresh undef (.adopt source target)

def resolve (s : State) (request : Nat) (value : V) (done : Bool) : Batch :=
  let result := packet s.replies.length
  some ({s with replies := s.replies ++ [.item value done]},
    [.settle request (.fulfilled result)])

def reject (s : State) (request : Nat) (e : V) : Batch := do
  let reason ← native e
  return ({s with replies := s.replies ++ [.failure e]},
    [.settle request (.rejected reason)])

def ordinaryAwait (s : State) (fresh : Nat) (v : V) (tag : Task) : Batch := do
  let h ← match v with
    | .primitive _ => some s.heap
    | .object id => do
      let (.primitive .undef,h) ← normal (read s.heap id (key "then")) | none
      pure h
    | .symbol _ => none
  let value ← native v
  return ({s with heap := h},awaitValue fresh value tag)

def transfer (s : State) (fresh request : Nat) (tr : Transition) : Batch := do
  let (c,h) ← tr
  let t := {s with heap := h}
  match c with
  | .record id => ordinaryAwait t fresh (.object id) (.record request id)
  | .recovered e => ordinaryAwait t fresh e (.explicit request)
  | .absent v => ordinaryAwait t fresh v (.missing request)
  | .yielded v => resolve t request v false
  | .reject e => reject t request e

/-- The internal result of a manual async iterator is awaited before
looking at done and value. A not-done payload is never re-assimilated. -/
def resumeRecord (form : Form) (s : State) (fresh request id : Nat) (v : Async.Value) :
    Batch := do
  guard (v.same (.object id))
  transfer s fresh request (afterRecord form s.heap id)

def argument : Async.Value → Option V
  | .scalar d => some (.primitive d)
  | .object id => some (.object id)
  | _ => none

def resumeReturn (s : State) (fresh request : Nat) (v : Async.Value) : Batch := do
  let x ← argument v
  transfer s fresh request (issue s.heap .leave x)

def finishReturn (s : State) (request : Nat) (v : Async.Value) : Batch := do
  resolve s request (← argument v) true

theorem preserve_token (prior : List Event) (op : Method) (fresh request : Nat) :
    let f := Form.caught op
    resumeRecord f {heap := realm f prior} fresh request 2 (.object 2) =
      some ({heap := realm f (prior ++ [.readDone 2,.readValue 2,.thrown token,.caught token])},
        awaitValue fresh (.object 3) (.explicit request)) := by
  dsimp only
  unfold resumeRecord transfer
  rw [abrupt_caught]
  rfl

theorem raw_payload (prior : List Event) (fresh request : Nat) :
    resumeRecord .rawPromise {heap := realm .rawPromise prior} fresh request 1 (.object 1) =
      some ({heap := realm .rawPromise ((prior ++ [.readDone 1]) ++ [.readValue 1]),
             replies := [.item innerPromise false]},[.settle request (.fulfilled (packet 0))]) := by
  unfold resumeRecord transfer
  rw [promise_payload]
  rfl

end JsProof.Test262.AsyncYieldMethod
