import Test262AsyncInterleavedProjection
import Test262AsyncEdgeQueue

/-!
Three clients share the same promise store. Slot zero is the initial
async invocation or async generator request. All then calls allocate
fresh result capabilities, including ignored return values. Only one
iterator request is outstanding at a time. The expected array is used
by checkAssertions and never by the production of observations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Interleaved
inductive Flavor where
  | pair
  | generator
  | walk (n : Nat)
  deriving DecidableEq, Lean.ToExpr

structure Program where
  flavor : Flavor
  expected : List Entry
  deriving DecidableEq, Lean.ToExpr

inductive Reaction where
  | first
  | second
  | afterSecond
  | returned
  | compare
  | yieldValue (n id : Nat)
  | consume (n id : Nat)
  | tick (n dest : Nat)
  | install (child parent : Nat)
  | forward (parent ignored : Nat)
  | report (dest : Nat)
  deriving DecidableEq

/-- While the async generator is awaiting the yield argument, its
request is pending. Only the resulting fulfillment may wake the loop. -/
inductive Status where
  | once
  | twice
  | returning
  | producing (current id : Nat)
  | suspended (current id : Nat)
  | last (id : Nat)
  | done
  deriving DecidableEq

structure State where
  status : Status
  actual : List Entry
  checked : List (List Entry) := []
  reports : List (List Async.Value) := []

abbrev Tasks := Async.State Reaction
abbrev Job := Async.Job Reaction
abbrev Op := AsyncEdge.Op Reaction
abbrev World := AsyncEdge.World Reaction State

def success : Async.Outcome := .fulfilled (.scalar .undef)
def mismatch : Async.Outcome := .rejected (.testError 0)
def number (n : Nat) : Async.Outcome := .fulfilled (.scalar (.number (.ofNat n)))
def object (n : Nat) : Async.Outcome := .fulfilled (.object n)

def exposed (j : Job) : Option Pulse :=
  match j.1 with
  | .yieldValue n _ => some (.yieldValue n)
  | .consume n _ => some (.consume n)
  | .tick n _ => some (.counter n)
  | .report _ => some .report
  | _ => none

def visible : List Job → List Pulse
  | [] => []
  | j::js =>
    match exposed j with
    | none => visible js
    | some pulse => pulse :: visible js

def request (n id : Nat) : Status × List Op :=
  if n = 0 then
    (.last id,[.alloc,.settle id (object id),.on id (.consume 0 id)])
  else
    (.producing n id,[.alloc,.alloc,.settle (id+1) (number n),
      .on (id+1) (.yieldValue n id),.on id (.consume n id)])

def timerOps (n id : Nat) : List Op :=
  [.alloc,.settle id (number n),.alloc,.on id (.tick n (id+1))]

def notifyOps (ok : Bool) (id : Nat) : List Op :=
  [.alloc,.settle id (if ok then success else mismatch),.alloc,.on id (.report (id+1))]

def first (g : Flavor) :=
  match g with
  | .pair => [awaited 1,promised 1]
  | .generator => [text "await",.number 1]
  | .walk n => [promised (n*2)]

def launch (p : Program) : Option World :=
  match p.flavor with
  | .pair | .generator =>
    AsyncEdge.send {} (some (⟨.once,first p.flavor,[],[]⟩,
      [.alloc,.alloc,.settle 1 success,.on 1 .first,
       .alloc,.settle 2 success,.alloc,.on 2 .second,
       .alloc,.on 3 .compare,.alloc,.on 4 (.report 5)]))
  | .walk n =>
    let (stage,next) := request n 1
    let xs := first p.flavor
    let s : State := ⟨stage,xs,if n = 0 then [xs] else [],[]⟩
    let jobs := if n = 0 then notifyOps (decide (xs = p.expected)) 2 else timerOps (n*2-1) 3
    AsyncEdge.send {} (some (s,.alloc :: next ++ jobs))

def appended (s : State) (v : Entry) : State := {s with actual := s.actual ++ [v]}
def observed (s : State) : State := {s with checked := s.checked ++ [s.actual]}

structure Commands where
  state : State
  jobs : List Op
  adoption : Option (Nat × Nat) := none

end JsProof.Test262.Interleaved
