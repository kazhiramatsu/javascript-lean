import Test262PromiseMethodLex
import Test262PromiseExecutorConstructor

/-!
Synchronous custom capabilities. The constructor publishes exactly two callable arguments. Their identities remain distinct from every per-index closure. For allSettled the two closures at an index refer to one shared AlreadyCalled guard.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseBarrier
open Values

abbrev Helpers := Bool
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev lexAll := PromiseMethod.lexAll

inductive Method where
  | all | settled | any | race
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.aggregate : Method → Bool
  | .race => false
  | _ => true

inductive Atom where
  | undef
  | string (s : Text)
  | number (n : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

structure Answer where
  reject : Bool
  value : Atom
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Callback where
  | direct (reject : Bool)
  | element (index : Nat) (reject : Bool)
  deriving Repr, DecidableEq

def Method.callback (m : Method) (i : Nat) (reject : Bool) : Callback :=
  match m,reject with
  | .all,false | .any,true | .settled,_ => .element i reject
  | .race,_ | .any,false | .all,true => .direct reject

def Callback.guardIndex : Callback → Option Nat
  | .direct _ => none
  | .element i _ => some i

theorem Method.distinct (m : Method) (i : Nat) :
    m.callback i false ≠ m.callback i true := by
  cases m <;> intro h <;> cases h

theorem Method.identity (m : Method) (i j : Nat) (r : Bool) :
    m.callback i r = m.callback j r ↔ (m.callback i r).guardIndex = none ∨ i = j := by
  cases m <;> cases r <;> simp [callback,Callback.guardIndex]

theorem settled_shared (i : Nat) :
    (Method.settled.callback i false).guardIndex = some i ∧
    (Method.settled.callback i true).guardIndex = some i :=
  ⟨rfl,rfl⟩

inductive Key where
  | first (reject : Bool)
  | second (reject : Bool)
  | third (reject : Bool)
  | single (reject : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Ref where
  | current (reject : Bool)
  | saved (slot : Key)
  | capability (reject : Bool)
  deriving Repr, Lean.ToExpr

inductive ArrayRef where
  | values | errors | valuesArray | errorArray
  deriving Repr, Lean.ToExpr

inductive Observation where
  | count (expected : Nat)
  | called (second : Bool) (expected : Nat)
  | same (left right : Ref) (equal : Bool)
  | length (src : ArrayRef) (expected : Nat)
  | array (src : ArrayRef)
  | index (src : ArrayRef) (i : Nat) (expected : Atom)
  | settled (src : ArrayRef) (expected : List Answer)
  | aggregate
  | expectedError
  | sequenceLength (expected : Nat)
  | sequence
  deriving Repr, Lean.ToExpr

def Observation.helper : Observation → Bool
  | .settled .. | .sequence => true
  | _ => false

inductive Command where
  | observe (test : Observation)
  | increment (second : Bool)
  | save (slot : Key) (reject : Bool)
  | call (fn : Ref) (v : Atom) (checkUndefined : Bool)
  deriving Repr, Lean.ToExpr

inductive Save where
  | none | valuesArray | errorArray | error
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Handler where
  | inspect (reject : Bool) (save : Save) (checks : List Observation)
  | sequence (reject : Bool)
  | identity (reject : Bool)
  | abrupt
  deriving Repr, Lean.ToExpr

structure File where
  method : Method
  handler : Handler
  before : List Observation
  items : List (List Command)
  after : List Command
  deriving Repr, Lean.ToExpr

def Handler.helper : Handler → Bool
  | .inspect _ _ checks => checks.any Observation.helper
  | _ => false

def Command.helper : Command → Bool
  | .observe o => o.helper
  | _ => false

def File.helper (f : File) : Bool :=
  f.handler.helper || f.before.any Observation.helper ||
  f.items.any (fun xs => xs.any Command.helper) || f.after.any Command.helper

end JsProof.Test262.PromiseBarrier
