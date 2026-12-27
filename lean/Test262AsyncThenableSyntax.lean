import Test262PromiseMethodOnce
import Test262AsyncPromiseIterLex

/-!
ECMA-262 (2025) §§27.2.1.3, 27.2.2.2, 27.2.4. Thenable methods and
delayed reactions close over different scopes. The shared PromiseMethod
world stores native promise objects, resolving functions and FIFO jobs.
The immutable declaration table supplies then bodies. Callback code uses
fresh capability keys, separately from the existing chaining interpreter.
Object tags 1 and 2 denote fresh aggregate error and array identities.
Ordinary source object identities begin at 4.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncThenable
open PromiseMethod (Pair World)
open Async (Outcome)

inductive Action where
  | invoke (request : Outcome)
  | increment
  | push (n : Nat)
  deriving Repr, Lean.ToExpr

inductive Body where
  | now (commands : List Action) (abrupt : Option Async.Value)
  | later (executor reaction : List Action)
  deriving Repr, Lean.ToExpr

inductive Property where
  | missing
  | poison (saved : String)
  | method (body : Body)
  deriving Repr, Lean.ToExpr

structure Decl where
  name : String
  id : Nat
  property : Property
  deriving Repr, Lean.ToExpr

def Decl.value (d : Decl) := Async.Value.object d.id

def Property.descriptor : Property → PromiseMethod.Then
  | .missing => .none
  | .poison x => .accessor (.read x)
  | .method _ => .callable (.custom [])

inductive Field where
  | status | value | reason
  deriving Repr, Lean.ToExpr

inductive Focus where
  | payload | counter | sequenceLength
  | arrayLength | index (i : Nat) | field (i : Nat) (key : Field)
  | errorsLength | error (i : Nat)
  deriving Repr, Lean.ToExpr

inductive Check where
  | same (focus : Focus) (expected : Async.Value)
  | strict (expected : Async.Value) (message : Values.Text)
  | aggregate
  | sequence
  | settled (expected : Outcome)
  deriving Repr, Lean.ToExpr

def Check.needsHelper : Check → Bool
  | .sequence | .settled _ => true
  | _ => false

structure Client where
  rejection : Bool
  chained : Bool
  fallback : Option Values.Text
  checks : List Check
  deriving Repr, Lean.ToExpr

structure File where
  declarations : List Decl
  counter : Bool
  sequence : Option (Nat × Nat)
  operation : AsyncPromiseIter.Op
  inputs : List Async.Value
  client : Client
  deriving Repr, Lean.ToExpr

def File.helper (f : File) : Bool := f.client.checks.any Check.needsHelper

def File.body (f : File) (receiver : Async.Value) : Option Body := do
  let .method code ← PromiseMethod.lookup receiver
    (f.declarations.map fun d => (d.value,d.property)) | none
  return code

def File.base (f : File) : World :=
  { globals := f.declarations.map fun d => (d.name,.value d.value)
    nextObject := 4 + f.declarations.length
    methods := f.declarations.map fun d => (d.value,d.property.descriptor)
    helpers := f.helper
    array := f.sequence.isSome
    sequence := match f.sequence with
      | none => []
      | some (n,_) => [PromiseMethod.number n] }

inductive Callback where
  | element (index : Nat)
  | delayed (captured : Pair) (commands : List Action)
  | inspect
  | report
  deriving Repr

abbrev Rows := List (Nat × Outcome)

structure Sample where
  value : Outcome
  rows : Rows
  count : Nat
  sequence : List Async.Value
  deriving Repr

inductive Event where
  | enter (receiver : Async.Value) (pair : Pair)
  | executor (inner : Pair)
  | resume (outer : Pair)
  | request (pair : Pair) (arg : Outcome) (ignored : Bool)
  | increment
  | push (n : Nat)
  | item (index : Nat) (r : Outcome)
  | inspect (sample : Sample)
  | report
  deriving Repr

structure State where
  world : World
  callbacks : List (Pair × Callback) := []
  rows : Rows := []
  count : Nat := 0
  sample : Option Sample := none
  trace : List Event := []
  deriving Repr

def State.log (s : State) (e : Event) := {s with trace := s.trace ++ [e]}

def State.replace (s : State) (w : World) := {s with world := w}

def aggregateCap : Pair := ⟨0,0⟩
def aggregateError : Async.Value := .object 1
def arrayValue : Async.Value := .object 2
def failure : Async.Value := .testError 3

theorem distinct (i : Nat) :
    Async.Value.object (4+i) ≠ aggregateError ∧ Async.Value.object (4+i) ≠ arrayValue := by
  rw [Nat.add_comm 4 i]
  constructor <;> intro eq <;> cases eq

end JsProof.Test262.AsyncThenable
