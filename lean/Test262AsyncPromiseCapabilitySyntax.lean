import Test262PromiseMethod
import Test262AsyncPromiseIterLex

/-!
A promise capability need not contain a fresh promise. Its constructor may return a prior promise or an ordinary object. The observable actions distinguish exceptions, rejection and delivery through a non-native resolver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseCapability
open Values (Text)
open PromiseMethod (World Pair)
open Async (Outcome)

structure Counts where
  next : Nat
  returns : Nat
  calls : Nat
  deriving Repr, Lean.ToExpr

inductive File where
  | empty (settled poison : Bool) (wrong mismatch : Text)
  | exhausted (replace : Bool) (expected : Counts) (wrong : Text)
  | aborted (n calls : Nat) (wrong : Text)
  | derived
  | custom (mismatch wrong : Text)
  | self (race : Bool) (wrong missing classError : Text)
  deriving Repr, Lean.ToExpr

def File.exotic : File → Bool
  | .derived => true
  | _ => false

def File.chained : File → Bool
  | .exhausted .. | .aborted .. => true
  | _ => false

def File.expected : File → Outcome
  | .empty .. | .aborted .. => .rejected (.testError 0)
  | .exhausted false .. => .rejected (.object 0)
  | .exhausted true .. => .rejected (.testError 2)
  | .self race .. => .rejected (.object (if race then 1 else 0))
  | .derived | .custom .. => .fulfilled (.object 0)

inductive Reason where
  | saved (e : Async.Value)
  | fresh
  deriving Repr

inductive Resolver where
  | native (cap : Pair) (reject : Bool)
  | raising (id : Nat) (reason : Reason)
  | rejecting (cap : Pair) (replace : Bool)
  | external (reject : Bool)
  deriving Repr

structure Capability where
  result : Async.Value
  resolve : Resolver
  reject : Resolver
  deriving Repr

inductive Builder where
  | intrinsic
  | custom (reason : Reason) (replace : Bool)
  | returning (cap : Pair)
  | subclass (v : Async.Value)
  deriving Repr

inductive Position where
  | done | live
  deriving Repr, DecidableEq

inductive Action where
  | create (target : Nat)
  | enter (target : Nat)
  | throws (target : Nat) (input reason : Async.Value)
  | reject (target : Nat) (reason forwarded : Async.Value)
  | acquire
  | next (p : Position)
  | arrayNext (position : Position)
  | close (callsReturn : Bool)
  | aggregate (reason errors : Async.Value)
  | array (value : Async.Value)
  | override (enabled : Bool)
  | capture (cap : Pair)
  | identity (v : Async.Value)
  | resolveRead (poisoned : Bool)
  | cast (p : Nat)
  | explicit (result : Async.Value)
  | derived (changed : Bool)
  | observe (target : Nat) (output : Async.Value)
  deriving Repr, DecidableEq

structure State where
  world : World := {}
  actions : List Action := []
  override : Bool := false
  bad : Bool := false
  deriving Repr

def Action.counted : Action → Bool
  | .create _ | .enter _ | .throws .. | .reject .. | .acquire | .next _ | .close true => true
  | _ => false

def Action.advances : Action → Bool
  | .next _ => true
  | _ => false

def Action.returns : Action → Bool
  | .close true => true
  | _ => false

def State.counts (s : State) : Counts :=
  ⟨(s.actions.filter Action.advances).length,(s.actions.filter Action.returns).length,
    (s.actions.filter Action.counted).length⟩

structure Target where
  source : Pair
  returned : Async.Value
  deriving Repr

end JsProof.Test262.AsyncPromiseCapability
