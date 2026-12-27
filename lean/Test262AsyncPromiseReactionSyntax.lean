import Test262PromiseMethod
import Test262WriteSyntax
import Test262AsyncPromiseIterSyntax

/-!
The profile models ordinary reactions in a Script with a fixed realm. The supplied receiver and actual argument list are explicit. A later block runs as one job and can install new reactions inside that job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseReaction
open Async (Outcome)
open Values (Text)

abbrev Modes := Destructuring.Write.Modes

-- A single pristine Script realm. The global this value and the source
-- object have distinct identities. User Errors receive fresh larger IDs.
def globalValue := Async.Value.object 0
def objectValue := Async.Value.object 1

inductive Counter where
  | fulfilled | rejected | constructorReads
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Term where
  | literal (v : Values.Datum)
  | obj
  | expected
  | receiver
  | argument
  | arity
  | text
  | counter (name : Counter)
  | length
  deriving Repr, Lean.ToExpr

inductive Probe where
  | strict (x y : Term)
  | same (x y : Term)
  | consecutive
  deriving Repr, Lean.ToExpr

-- The monitor retains both the literal prefix and any interpolated
-- payload. The profile observes a nonempty diagnostic as failure.
structure Diagnostic where
  message : Text
  detail : Option Term
  deriving Repr, Lean.ToExpr

inductive Effect where
  | push (v : Term)
  | inc (cell : Counter)
  | append (v : Text)
  | report (v : Term)
  | guardTest (probe : Probe) (failure : Diagnostic)
  | assertion (probe : Probe)
  | raise (testError : Bool)
  deriving Repr, Lean.ToExpr

inductive Handler where
  | absent
  | done
  | callback (body : List Effect)
  deriving Repr, Lean.ToExpr

structure Link where
  ok : Handler
  err : Handler
  deriving Repr, Lean.ToExpr

-- Sources have stable indices. A deferred block can register reactions
-- on existing sources, then invoke a resolver captured during creation.
inductive Action where
  | effect (op : Effect)
  | resolve (slot : Nat) (input : Outcome)
  | chain (slot : Nat) (links : List Link)
  deriving Repr, Lean.ToExpr

inductive Top where
  | action (step : Action)
  | later (body : List Action) (links : List Link)
  deriving Repr, Lean.ToExpr

structure Program where
  sources : List (Option Outcome)
  code : List Top
  helper : Bool := false
  getter : Bool := false
  expected : Option Bool := none
  deriving Repr, Lean.ToExpr

structure Config where
  strict : Bool
  getter : Bool
  expected : Option Bool
  deriving Repr

def Program.config (p : Program) (strict : Bool) : Config := ⟨strict,p.getter,p.expected⟩

inductive Target where
  | ordinary (link : Link)
  | deferred (body : List Action)
  deriving Repr

structure Reaction where
  source : Nat
  dest : Nat
  target : Target
  deriving Repr

abbrev Job := Async.Job Reaction

structure Frame where
  receiver : Async.Value
  arguments : List Async.Value
  deriving Repr, DecidableEq

inductive Event where
  | registered (source dest : Nat)
  | settle (dest : Nat) (input : Outcome)
  | increment (name : Counter)
  | append (text : Text)
  | push (v : Async.Value)
  | check (ok : Bool)
  | report (v : Async.Value)
  | diagnostic (message : Text) (detail : Option Async.Value)
  | raise (reason : Async.Value)
  deriving Repr

structure Core where
  tasks : Async.State Reaction := {}
  trace : List Event := []
  deriving Repr

structure Entry where
  job : Job
  frame : Option Frame
  prior : List Event
  after : List Event
  result : Outcome
  deriving Repr

structure World where
  core : Core
  journal : List Entry := []
  deriving Repr

end JsProof.Test262.AsyncPromiseReaction
