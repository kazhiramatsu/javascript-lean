import Test262AsyncReentryObject
import Test262AsyncEdgeQueue

/-!
Pristine native promises. Only the Queue and Promise models create object and
promise identities. The first three method calls have distinct identifiers.
The native iterator result is projected only after a matching job.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncReentry
open AsyncGeneratorQueue (Request Response Continuation Step Cursor)
open AsyncGeneratorRequests (Buffer ended)
open Async (Outcome)
open Values (Datum Text)

inductive Expected where
  | datum (value : Datum)
  | caught
  deriving Repr, Lean.ToExpr

structure Fields where
  order : Nat
  value : Expected
  done : Bool
  deriving Repr, Lean.ToExpr

/-- The tail is reached only on a normal resumption. It is deliberately
    present in the program even though the reentrant request is abrupt. -/
inductive Tail where
  | trap (message : Text)
  | another (second : Datum)
  deriving Repr, Lean.ToExpr

inductive Interrupt where
  | returning (arg : Datum) (check : Fields)
  | throwing (message : Text)
  deriving Repr, Lean.ToExpr

def Interrupt.request : Interrupt → Request
  | .returning v _ => .ret v
  | .throwing _ => .raise .saved

def Interrupt.reply : Interrupt → Response
  | .returning v _ => .item (.scalar v) true
  | .throwing _ => .reject (.object 0)

inductive Simple where
  | next | ret
  deriving Repr, Lean.ToExpr

def Simple.request : Simple → Request
  | .next => .next
  | .ret => .ret .undef

inductive Program where
  | one (method : Simple) (inspect : Bool)
  | message (text : Text)
  | nested (v : Datum) (inner : Interrupt) (tail : Tail) (first last : Fields)
  deriving Repr, Lean.ToExpr

def Program.asyncFlag : Program → Bool
  | .one _ inspect => inspect
  | _ => true

inductive Phase where
  | executing | draining | completed
  deriving Repr, DecidableEq

inductive Stamp where
  | yielding | returning | inspect | first | middle | last
  | rescueOuter | rescueInner | report
  deriving Repr, DecidableEq

inductive Task where
  | awaitValue (id : Nat) (k : Continuation)
  | inspect (dst : Nat)
  | first (dst : Nat)
  | middle (dst : Nat)
  | last (id dst : Nat)
  | rescue (inner : Bool) (dst : Nat)
  | report (dst : Nat)
  deriving Repr

def Task.stamp : Task → Stamp
  | .awaitValue _ (.yielding _) => .yielding
  | .awaitValue .. => .returning
  | .inspect _ => .inspect
  | .first _ => .first
  | .middle _ => .middle
  | .last .. => .last
  | .rescue false _ => .rescueOuter
  | .rescue true _ => .rescueInner
  | .report _ => .report

structure Actor where
  phase : Phase := .executing
  queue : Buffer := {}
  ready : Bool := false
  caught : Option Async.Value := none
  order : Nat := 0
  seen : Option Phase := none
  checks : List Bool := []
  reports : List Async.Value := []
  assignments : List Text := []
  heap : GeneratorMeta.Store := {extra := ()}
  history : List Stamp := []

abbrev Op := AsyncEdge.Op Task
abbrev Transition := Option (Actor × List Op)
abbrev World := AsyncEdge.World Task Actor

def resultFields (s : Actor) (item : Async.Value) (done : Bool) (expect : Fields) : Actor :=
  {s with order := s.order + 1, checks := s.checks ++
    [Async.Value.same (.scalar (.number (.ofNat (s.order+1)))) (.scalar (.number (.ofNat expect.order))),
    match expect.value with
      | .datum v => Async.Value.same item (.scalar v)
      | .caught => s.caught.any (·.same (.object 0)),
    decide (done = expect.done)]}

theorem increments (s : Actor) (item : Async.Value) (done : Bool) (expect : Fields) :
    (resultFields s item done expect).order = s.order + 1 ∧
    (resultFields s item done expect).checks.length = s.checks.length + 3 := by
  refine ⟨rfl,?_⟩
  change (s.checks ++ [_,_,_]).length = _
  rw [List.length_append]
  rfl

end JsProof.Test262.AsyncReentry
