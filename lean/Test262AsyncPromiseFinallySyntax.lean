import Test262PromiseMethod
import Test262AsyncPromiseIterLex

/-!
Closed scripts observing a derived constructor, a same-constructor promise result, or generated functions passed to then. The reaction queue and shared resolving pair cells come from PromiseMethod.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseFinally
open PromiseMethod (Pair Tag World)
open Async (Outcome)

inductive Seed where
  | create | resolve | reject
  deriving Repr, DecidableEq, Lean.ToExpr

structure Expected where
  length : Nat
  name : Values.Text
  deriving Repr, DecidableEq, Lean.ToExpr

inductive File where
  | count (seed : Seed) (expected : Nat)
  | reuse (rejection : Bool) (numeral total hits index : Nat)
  | thunk (rejection : Bool) (table : List Expected) (first second : Nat)
  | resolving (numeral : Nat) (reject : Bool) (expected : Expected)
  deriving Repr, Lean.ToExpr

def File.helper : File → Bool
  | .count .. | .reuse .. => false
  | .thunk .. | .resolving .. => true

def File.isResolving : File → Bool
  | .resolving .. => true
  | _ => false

def File.hasHost : File → Bool
  | .thunk .. => false
  | _ => true

def File.hasBoth : File → Bool
  | .reuse false .. | .count .resolve .. | .count .create .. => false
  | _ => true

def original := Async.Value.object 0

def File.initial : File → Outcome
  | .count seed _ => Async.outcome (seed == .reject) Async.undef
  | .reuse reject .. | .thunk reject .. => Async.outcome reject original
  | .resolving n .. => .fulfilled (PromiseMethod.number n)

def File.expected : File → Outcome
  | .resolving .. => Async.unitResult
  | .reuse true n .. => .rejected (PromiseMethod.number n)
  | f => f.initial

inductive Constructor where
  | native | subclass | counted
  deriving Repr, DecidableEq

def File.family : File → Constructor
  | .count .. => .counted
  | .reuse .. => .subclass
  | _ => .native

inductive Generated where
  | thenFinally (reject : Bool)
  | captured (r : Outcome)
  | resolving (cap : Pair) (reject : Bool)
  deriving Repr, DecidableEq

inductive Handler where
  | generated (fn : Generated)
  | observer | returned | done
  deriving Repr, DecidableEq

inductive Route where
  | cleanup
  | returned
  | observer (both : Bool)
  | host
  | recover (r : Outcome)
  | forward (cap : Pair)
  deriving Repr, DecidableEq

structure Call where
  source : Nat
  route : Route
  child : Pair
  exposed : Bool
  forwarded : Nat
  deriving Repr

inductive Cause where
  | explicit | resolve | reject | chain | cleanup | restore | adoption | returned
  deriving Repr, DecidableEq

structure Birth where
  id : Nat
  family : Constructor
  cause : Cause
  deriving Repr, DecidableEq

structure State where
  world : World := {}
  count : Nat := 0
  allocations : List Birth := []
  calls : List Call := []
  observed : List Outcome := []
  deriving Repr

def State.replace (s : State) (world : World) := {s with world}
def State.publicCalls (s : State) := s.calls.filter Call.exposed
def State.on (s : State) (id : Nat) := s.publicCalls.filter (fun c => c.source == id)

def Route.target (r : Route) (cap : Pair) : Tag :=
  match r with
  | .cleanup => .reaction cap (.cleanup (.callback []))
  | .returned => .reaction cap (.thenPair (.callback []) .absent)
  | .observer _ => .reaction cap (.thenPair .absent .absent)
  | .host => .reaction cap (.thenPair .done .done)
  | .recover answer => .restore cap answer
  | .forward target => .forward target cap

def Route.cause : Route → Cause
  | .recover _ => .restore
  | .forward _ => .adoption
  | _ => .chain

def Route.internal : Route → Bool
  | .recover _ | .forward _ => true
  | _ => false

end JsProof.Test262.AsyncPromiseFinally
