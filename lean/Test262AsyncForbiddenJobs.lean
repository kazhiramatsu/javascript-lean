import Test262AsyncHost
import Test262Reaction

/-!
ECMA-262 §§27.2.2, 27.2.5.4, 27.6.3. One settled promise, one counter
comparison and one final settlement. A rejected body is reported twice,
while a failed asynchronous comparison is reported once with its error.
A fulfilled final promise alone is therefore insufficient.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncForbidden
open Async (State Outcome unitResult undef)
open Reactions (Runs)

inductive Tag where
  | compare | notify
  deriving Repr, DecidableEq

abbrev Tasks := Async.State Tag
abbrev Job := Async.Job Tag

/-- The successful result of the single next request is the distinct
    non-thenable object {value:undefined, done:true} at identity 0.
    None of the callbacks can access the result object. -/
def response (generator bodyOK : Bool) : Outcome :=
  if bodyOK then (if generator then .fulfilled (.object 0) else unitResult)
  else .rejected (.testError 0)

def scheduled (generator bodyOK : Bool) : Option Tasks := do
  let initial ← ({} : Tasks).alloc.settle 0 (response generator bodyOK)
  let first ← initial.alloc.subscribe 0 .compare
  first.alloc.subscribe 1 .notify

structure World where
  tasks : Tasks
  reports : List Async.Value := []
  deriving Repr

def World.observed (s : World) : Async.Runtime :=
  { promises := { unhandled := s.tasks.unhandled }, reports := s.reports }

def World.settle (s : World) (id : Nat) (out : Outcome) : Option World := do
  let tasks ← s.tasks.settle id out
  pure {s with tasks}

def World.done (s : World) (id : Nat) (v : Async.Value) : Option World :=
  {s with reports := s.reports ++ [v]}.settle id unitResult

def nextResult (compared : Bool) : Outcome :=
  if compared then unitResult else .rejected (.testError 1)

/-- The first rejection handler really is $DONE. Its undefined return
    fulfills promise 1 and causes a second notification via promise 2. -/
def handle (compared : Bool) (s : World) : Job → Option World
  | (.compare,.fulfilled _) => s.settle 1 (nextResult compared)
  | (.compare,.rejected reason) => s.done 1 reason
  | (.notify,.fulfilled v) | (.notify,.rejected v) => s.done 2 v

def pop (s : World) : World := { s with tasks := {s.tasks with queue := s.tasks.queue.tail} }

def machine (compared : Bool) : Reactions.Engine World Job :=
  ⟨fun s => s.tasks.queue,pop,handle compared⟩

def opened (g ok : Bool) : World := ⟨(scheduled g ok).getD {},[]⟩

def continuation (ok compared : Bool) := if ok then nextResult compared else unitResult

def history (g ok compared : Bool) : List Job :=
  [(.compare,response g ok),(.notify,continuation ok compared)]

def interim (g ok compared : Bool) : World :=
  let start := pop (opened g ok)
  (handle compared start (.compare,response g ok)).getD start

def closed (g ok compared : Bool) : World :=
  let next := pop (interim g ok compared)
  (handle compared next (.notify,continuation ok compared)).getD next

def notifications (ok compared : Bool) : List Async.Value :=
  if ok then [if compared then undef else .testError 1]
  else [.testError 0,undef]

theorem registration (g ok : Bool) :
    scheduled g ok = some (opened g ok).tasks ∧
    (opened g ok).tasks.lookup 0 = some (.settled (response g ok)) ∧
    (opened g ok).tasks.lookup 1 = some (.pending [.notify]) ∧
    (opened g ok).tasks.lookup 2 = some (.pending []) ∧
    (opened g ok).tasks.queue = [(.compare,response g ok)] ∧
    (opened g ok).tasks.unhandled = [] := by
  cases g <;> cases ok <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem step_one (g ok compared : Bool) :
    handle compared (pop (opened g ok)) (.compare,response g ok) =
      some (interim g ok compared) ∧
    (interim g ok compared).tasks.queue = [(.notify,continuation ok compared)] ∧
    (interim g ok compared).tasks.lookup 1 = some (.settled (continuation ok compared)) ∧
    (interim g ok compared).reports = (if ok then [] else [.testError 0]) := by
  cases g <;> cases ok <;> cases compared <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem step_two (g ok compared : Bool) :
    handle compared (pop (interim g ok compared)) (.notify,continuation ok compared) =
      some (closed g ok compared) ∧
    (closed g ok compared).tasks.queue = [] ∧
    (closed g ok compared).tasks.unhandled = [] ∧
    (closed g ok compared).tasks.lookup 0 = some (.settled (response g ok)) ∧
    (closed g ok compared).tasks.lookup 1 = some (.settled (continuation ok compared)) ∧
    (closed g ok compared).tasks.lookup 2 = some (.settled unitResult) ∧
    (closed g ok compared).reports = notifications ok compared := by
  cases g <;> cases ok <;> cases compared <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem reactions (g ok compared : Bool) :
    Runs (machine compared) (opened g ok) (history g ok compared) (closed g ok compared) := by
  obtain ⟨first,queue,_⟩ := step_one g ok compared
  obtain ⟨second,idle,_⟩ := step_two g ok compared
  exact .next (js := []) (registration g ok).2.2.2.2.1 first
    (.next (js := []) queue second (.idle idle))

theorem budget (g ok compared : Bool) (n : Nat) :
    (∃ s, (machine compared).run (opened g ok) n = some s) ↔ 2 ≤ n :=
  (reactions g ok compared).budget n

theorem accepted (g ok compared : Bool) :
    Async.Accepted .normal (closed g ok compared).observed ↔ ok = true ∧ compared = true := by
  constructor
  · rintro ⟨_,_,_,_,v,reports,falsy⟩
    change (closed g ok compared).reports = [v] at reports
    rw [(step_two g ok compared).2.2.2.2.2.2] at reports
    cases ok with
    | false => cases reports
    | true =>
      cases compared with
      | true => exact ⟨rfl,rfl⟩
      | false => cases reports; cases falsy
  · rintro ⟨rfl,rfl⟩
    cases g <;> exact ⟨rfl,rfl,rfl,rfl,undef,rfl,rfl⟩

end JsProof.Test262.AsyncForbidden
