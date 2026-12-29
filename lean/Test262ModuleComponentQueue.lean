import Test262ModuleComponentCycle

/-!
Project jobs to the two shared capabilities, the executing starter,
and Promise.all. Host delivery of the two namespaces can be in either
order once both bodies have finished. Neither namespace exports then.
The marker can already be settled when the main module awaits it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
namespace JsProof.Test262.ModuleComponent.Queue
open ModuleCoordination (unit)

inductive Job where
  | enter | resume | complete | first | second | inspectLog
  deriving Repr, DecidableEq

-- Exactly the reactions with observable effects. Jobs for resolving the
-- aggregate are included even though they do not write the event log.
inductive Turn where
  | synchronous
  | release
  | resumed
  | ancestors
  | inspected
  deriving Repr, DecidableEq

abbrev Q := Async.State Job

def started := 0
def blocker := 1
def execution := 2
def left := 3
def right := 4
def both := 5

def setup (already : Bool) : Option Q := do
  let q := ({} : Q).alloc.alloc.alloc.alloc.alloc.alloc
  let q ← q.subscribe execution .complete
  let q ← q.subscribe blocker .resume
  if already then return ← (← q.settle started unit).subscribe started .enter
  (← q.subscribe started .enter).settle started unit

def consume (q : Q) (job : Job) : Option Q := do
  let (j,r) :: rest := q.queue | none
  guard (j == job && r == unit)
  return {q with queue := rest}

def dispatch (q : Q) : Option Q := do
  let q ← consume q .enter
  let q ← q.subscribe left .first
  let q ← q.subscribe right .second
  let q ← q.subscribe both .inspectLog
  q.settle blocker unit

def complete (q : Q) : Option Q := do
  let q ← consume q .resume
  q.settle execution unit

def deliver (q : Q) (lastFirst : Bool) : Option Q := do
  let q ← consume q .complete
  if lastFirst then return ← (← q.settle right unit).settle left unit
  (← q.settle left unit).settle right unit

def inspect (q : Q) (lastFirst : Bool) : Option Q := do
  let q ← consume q (if lastFirst then .second else .first)
  let q ← consume q (if lastFirst then .first else .second)
  let q ← q.settle both unit
  consume q .inspectLog

def trace (already lastFirst : Bool) : Option (List Turn) := do
  let q ← setup already
  let events := [Turn.synchronous]
  let q ← dispatch q
  let events := events ++ [.release]
  let q ← complete q
  let events := events ++ [.resumed]
  let q ← deliver q lastFirst
  let events := events ++ [.ancestors]
  let q ← inspect q lastFirst
  guard (q.queue.isEmpty && q.unhandled.isEmpty)
  return events ++ [.inspected]

theorem sameTurns (already lastFirst) :
    trace already lastFirst = some [.synchronous,.release,.resumed,.ancestors,.inspected] := by
  cases already <;> cases lastFirst <;> kernel_rfl

theorem no_early_resume (already) :
    (do consume (← setup already) .resume) = none := by
  cases already <;> kernel_rfl

theorem no_early_inspection (already lastFirst) :
    (do consume (← deliver (← complete (← dispatch (← setup already))) lastFirst) .inspectLog) =
      none := by
  cases already <;> cases lastFirst <;> kernel_rfl

end JsProof.Test262.ModuleComponent.Queue
