import Test262AsyncDelegateAcquire
import Test262AsyncEdgeComplete

/-!
ECMA-262 edition 16, §§15.5.5, 27.2.1, 27.2.2.2 and 27.7.5.3.
An abrupt next call immediately exits the generator. Reading then is
synchronous during promise resolution, but an abrupt getter rejects the
awaited promise. A callable then runs in its own host job. In this source
grammar the callable throws before using either resolving function.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncDelegate
open Async (Outcome)

inductive Fault where
  | typeError
  | reason
  | sentinel
  deriving DecidableEq

def Fault.error : Fault → Async.Value
  | .typeError => .object 5
  | .reason => .object 3
  | .sentinel => .testError 4

def fault : Reply → Option Fault
  | .typeError => some .typeError
  | .throwValue (.object 3) => some .reason
  | .throwValue (.object 4) => some .sentinel
  | _ => none

inductive Ready where
  | rejected (error : Fault)
  | primitive (value : Values.Datum)
  | result
  deriving DecidableEq

def Ready.outcome : Ready → Outcome
  | .rejected e => .rejected e.error
  | .primitive v => .fulfilled (.scalar v)
  | .result => .fulfilled (.object 2)

theorem Ready.supported (w : Ready) : w.outcome.supported = true := by cases w <;> rfl

inductive Motion where
  | immediate (error : Fault)
  | queued (value : Ready)
  | deferred (fn : Nat)
  deriving DecidableEq

def callable (q : Setup) (id : Nat) : Bool :=
  match siteAt id with
  | none => false
  | some s => match q.member s with
    | .method _ | .getter _ => true
    | _ => false

def resolveThen (q : Setup) (h : Store) : Option (Motion × Store) := do
  let (r,t) ← read q h .thenKey
  match r with
  | .normal (.object fn) =>
    if callable q fn then return (.deferred fn,t)
    return (.queued .result,t)
  | .normal _ => return (.queued .result,t)
  | e => return (.queued (.rejected (← fault e)),t)

def prepare (q : Setup) (h : Store) : Reply → Option (Motion × Store)
  | .normal (.primitive v) => some (.queued (.primitive v),h)
  | .normal (.object 2) => resolveThen q h
  | .normal _ => none
  | e => do return (.immediate (← fault e),h)

def start (q : Setup) : Option (Motion × Store) := do
  let (r,h) ← acquire q (initial q)
  prepare q h r

def thenJob (q : Setup) (h : Store) (fn : Nat) : Option (Ready × Store) := do
  let (r,t) := call q fn (.object 2) [.object 7,.object 8] h
  return (.rejected (← fault r),t)

inductive Answer where
  | failed (error : Fault)
  | yielded (value : Values.Number)
  deriving DecidableEq

def Answer.outcome : Answer → Outcome
  | .failed e => .rejected e.error
  | .yielded _ => .fulfilled (.object 9)

theorem Answer.supported (a : Answer) : a.outcome.supported = true := by cases a <;> rfl

def inspectValue (q : Setup) (h : Store) (done : Bool) : Option (Answer × Store) := do
  let (r,t) ← read q h .value
  match r with
  | .normal (.primitive (.number n)) =>
    if done then return (.failed .sentinel,t)
    return (.yielded n,t)
  | .normal _ => none
  | e => return (.failed (← fault e),t)

def inspectResult (q : Setup) (h : Store) : Option (Answer × Store) := do
  let (r,t) ← read q h .done
  match r with
  | .normal (.primitive (.flag done)) => inspectValue q t done
  | .normal _ => none
  | e => return (.failed (← fault e),t)

def resume (q : Setup) (h : Store) : Ready → Option (Answer × Store)
  | .rejected e => some (.failed e,h)
  | .primitive _ => some (.failed .typeError,h)
  | .result => inspectResult q h

variable {q : Setup} {h t : Store}

theorem primitive_ignores_then (q : Setup) (h : Store) (v : Values.Datum) :
    prepare q h (.normal (.primitive v)) = some (.queued (.primitive v),h) ∧
    resume q h (.primitive v) = some (.failed .typeError,h) := ⟨rfl,rfl⟩

theorem then_getter_throws
    (got : read q h .thenKey = some (.throwValue (.object 3),t)) :
    prepare q h (.normal (.object 2)) = some (.queued (.rejected .reason),t) := by
  rw [prepare,resolveThen,got]
  rfl

theorem then_method (body : q.member .thenKey = .method .raises)
    (got : read q h .thenKey = some (.normal (.object Site.thenKey.fn),t)) :
    prepare q h (.normal (.object 2)) = some (.deferred Site.thenKey.fn,t) ∧
    thenJob q t Site.thenKey.fn = some (.rejected .reason,
      note t (.call .thenKey (.object 2) [.object 7,.object 8])) := by
  constructor
  · have yes : callable q Site.thenKey.fn = true := by
      simp only [callable,site_roundtrip,body]
    rw [prepare,resolveThen,got]
    dsimp only [Bind.bind,Option.bind]
    rw [yes]
    rfl
  · have ran := method_body body t 2 [.object 7,.object 8]
    rw [applyValue] at ran
    rw [thenJob,ran]
    rfl

theorem then_data {a : Atom} (got : read q h .thenKey = some (.normal (a.literal .thenKey),t)) :
    prepare q h (.normal (.object 2)) = some (.queued .result,t) := by
  rw [prepare,resolveThen,got]
  cases a <;> rfl

theorem done_throws (got : read q h .done = some (.throwValue (.object 3),t)) :
    resume q h .result = some (.failed .reason,t) := by
  rw [resume,inspectResult,got]
  rfl

theorem value_throws {u : Store} {done : Bool}
    (test : read q h .done = some (.normal (.primitive (.flag done)),t))
    (got : read q t .value = some (.throwValue (.object 3),u)) :
    resume q h .result = some (.failed .reason,u) := by
  rw [resume,inspectResult,test]
  change inspectValue q t done = _
  rw [inspectValue,got]
  rfl

end JsProof.Test262.AsyncDelegate
