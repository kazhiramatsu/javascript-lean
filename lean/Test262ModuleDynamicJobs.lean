import Test262ModuleDynamicLoad

/-!
ECMA-262 (2025) §§13.3.10.2, 27.2.5, 27.6. Deliver rejection to
the exact import capability. All callbacks including $DONE pass through
native promise reactions in the shared FIFO. A failed assertion throws the
harness object and reaches the rejection branch of then.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleDynamic
open Values

open Async (Outcome)
abbrev Engine (α : Type) := Async.State α

def returned : Outcome := .fulfilled (.scalar .undef)
def assertionFailed : Outcome := .rejected (.testError 0)

def Assertion.observes (a : Assertion) (c : Cause) : Bool :=
  match a with
  | .name expected => c.name == some expected
  | .same msg => c.reason.same (.scalar (.text msg))
  | .defined => !(c.reason.same (.scalar .undef))

-- 'resume' handles an awaited abrupt completion. A generator request is
-- the capability returned by next(). In an ordinary async function this
-- same operation rejects the function's result promise.
inductive Reaction where
  | resume (id : Nat)
  | handle (id : Nat)
  | report (id : Nat)
  | finish (id : Nat)
  deriving Repr, DecidableEq

abbrev Scheduler := Engine Reaction

structure Layout where
  source : Nat
  watched : Nat
  caught : Nat
  reported : Nat
  outer : Option Nat
  deriving Repr, DecidableEq

def layout : Frame → Layout
  | .direct _ => ⟨0,0,1,2,none⟩
  | .inside .. => ⟨1,1,2,3,some 0⟩
  | .outside .. => ⟨1,0,2,3,some 0⟩

structure State where
  engine : Scheduler
  assertions : List (Async.Value × Bool) := []
  reports : List Outcome := []
  resumed : List Outcome := []
  deriving Repr

-- ToString can throw before the caller has a chance to subscribe.
-- For a host failure, the sole request can fail before or after registration.
-- A failed evaluation always goes through the evaluation promise.
def before (c : Cause) (early : Bool) : Bool :=
  match c with
  | .conversion _ => true
  | .evaluation _ | .linking _ => false
  | _ => early

def start (p : Program) (c : Cause) (early : Bool) : Option State := do
  guard p.frame.entersOnce
  let ids := layout p.frame
  let s : Scheduler := {}
  let s := if ids.outer.isSome then s.alloc else s
  let s := s.alloc
  let failure := Async.Outcome.rejected c.reason
  let now := before c early
  let s ← if now then s.settle ids.source failure else pure s
  let s ← if ids.source != ids.watched then s.subscribe ids.source (.resume ids.watched) else pure s
  let s ← s.alloc.subscribe ids.watched (.handle ids.caught)
  let s ← s.alloc.subscribe ids.caught (.report ids.reported)
  let s ← match p.frame, ids.outer with
    | .inside true _, some outer => s.subscribe ids.reported (.finish outer)
    | .inside false _, some outer => s.settle outer returned
    | _,_ => pure s
  let s ← if now then pure s else s.settle ids.source failure
  return { engine := s }

def react (p : Program) (c : Cause) (s : State) (job : Async.Job Reaction) :
    Option State := do
  let (action,outcome) := job
  match action with
  | .resume id =>
    let .rejected v := outcome | none
    let engine ← s.engine.settle id (.rejected v)
    return { s with engine, resumed := outcome :: s.resumed }
  | .handle id =>
    let .rejected v := outcome | none
    guard (v.same c.reason)
    let ok := p.test.observes c
    let engine ← s.engine.settle id (if ok then returned else assertionFailed)
    return { s with engine, assertions := (v,ok) :: s.assertions }
  | .report id =>
    let engine ← s.engine.settle id returned
    return { s with engine, reports := outcome :: s.reports }
  | .finish id =>
    let .fulfilled v := outcome | none
    guard (v.same (.scalar .undef))
    let engine ← s.engine.settle id returned
    return { s with engine, resumed := outcome :: s.resumed }

def pop (s : State) (rest : List (Async.Job Reaction)) :=
  { s with engine := {s.engine with queue := rest} }

def run (p : Program) (c : Cause) : Nat → State → Option State
  | 0,_ => none
  | fuel+1,s =>
    match s.engine.queue with
    | [] => some s
    | job :: rest => react p c (pop s rest) job >>= run p c fuel

end JsProof.Test262.ModuleDynamic
