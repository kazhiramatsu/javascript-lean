import Test262ModuleImportReaction
import Test262Reflexivity

/-!
Projection on reactions that can wake a module or run an observer.
Each withResolvers signal is independent. A handler returning a promise
is followed by forwarding, never by a synchronous continuation. The
host can deliver either finished import to Promise.all first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace JsProof.Test262.ModuleOverlap.Queue
open Values
open ModuleImportReaction (normal)

inductive Job where
  | middle | resumeMiddle | endMiddle | forwardMiddle | right
  | forwardSignal | release | resume | propagate | leftValue | rightValue
  | forwardArray | inspectLog | report
  deriving Repr, DecidableEq

abbrev Q := Async.State Job
def gate := 0
def started := 1
def signal := 2
def leftImport := 3
def middleImport := 4
def rightImport := 5
def firstLink := 6
def secondLink := 7
def thirdLink := 8
def fourthLink := 9
def gateExecution := 10
def pauseExecution := 11
def aggregate := 12
def literal := 13

def obj (n : Nat) := Async.Outcome.fulfilled (.object n)
def engine := (List.range 14).foldl (fun q _ => q.alloc) ({} : Q)

def take (q : Q) (job : Job) (o := normal) : Option Q := do
  let (actual,r)::rest := q.queue | none
  guard (actual == job && r == o)
  return {q with queue := rest}

-- The host and promise handlers may deliver before or after PerformPromiseThen.
def attach (q : Q) (id : Nat) (j : Job) (o : Async.Outcome) (early : Bool) : Option Q := do
  if early then
    let t ← q.settle id o
    t.subscribe id j
  else
    let t ← q.subscribe id j
    t.settle id o

def setup (early : Bool) : Option Q := do
  let q ← engine.subscribe gateExecution .propagate
  let q ← q.subscribe gate .resume
  let q ← q.subscribe firstLink .right
  let q ← q.subscribe secondLink .release
  let q ← q.subscribe thirdLink .inspectLog
  let q ← q.subscribe fourthLink .report
  attach q started .middle normal early

def middle (q : Q) (early : Bool) : Option Q := do
  let q ← take q .middle
  let q ← q.subscribe pauseExecution .endMiddle
  let q ← attach q literal .resumeMiddle normal true
  let q ← take q .resumeMiddle
  let q ← q.settle pauseExecution normal
  let q ← take q .endMiddle
  let q ← attach q middleImport .forwardMiddle (obj 1) early
  let q ← take q .forwardMiddle (obj 1)
  q.settle firstLink (obj 1)

def attachRight (q : Q) (early : Bool) : Option Q := do
  let q ← take q .right (obj 1)
  let q ← attach q signal .forwardSignal normal early
  let q ← take q .forwardSignal
  q.settle secondLink normal

def release (q : Q) : Option Q := do
  let q ← take q .release
  let q ← q.settle gate normal
  let q ← q.subscribe leftImport .leftValue
  let q ← q.subscribe rightImport .rightValue
  q.subscribe aggregate .forwardArray

def resumed (q : Q) : Option Q := do
  let q ← take q .resume
  let q ← q.settle gateExecution normal
  take q .propagate

def deliver (q : Q) (lastFirst : Bool) : Option Q := do
  let q ← if lastFirst then do
    let t ← q.settle rightImport (obj 2)
    t.settle leftImport (obj 0)
  else do
    let t ← q.settle leftImport (obj 0)
    t.settle rightImport (obj 2)
  let q ← take q (if lastFirst then .rightValue else .leftValue) (obj (if lastFirst then 2 else 0))
  let q ← take q (if lastFirst then .leftValue else .rightValue) (obj (if lastFirst then 0 else 2))
  let q ← q.settle aggregate (obj 3)
  let q ← take q .forwardArray (obj 3)
  q.settle thirdLink (obj 3)

def finish (q : Q) : Option Q := do
  let q ← take q .inspectLog (obj 3)
  let q ← q.settle fourthLink normal
  take q .report

def resolved (q : Q) (i : Nat) :=
  match q.lookup i with
  | some (.settled (.fulfilled _)) => true
  | _ => false

def quiet (q : Q) :=
  q.queue.isEmpty && q.unhandled.isEmpty && (List.range q.fresh).all (resolved q)

structure Choices where
  startFirst : Bool
  middleFirst : Bool
  signalFirst : Bool
  lastFirst : Bool

inductive Turn where
  | launch | middle | right | release | ancestors | join | observe
  deriving Repr, DecidableEq

def trace (c : Choices) : Option (List Turn) := do
  let q ← setup c.startFirst
  let t := [Turn.launch]
  let q ← middle q c.middleFirst
  let t := t ++ [.middle]
  let q ← attachRight q c.signalFirst
  let t := t ++ [.right]
  let q ← release q
  let t := t ++ [.release]
  let q ← resumed q
  let t := t ++ [.ancestors]
  let q ← deliver q c.lastFirst
  let t := t ++ [.join]
  let q ← finish q
  guard (quiet q)
  return t ++ [.observe]

theorem protocol (c : Choices) :
    trace c = some [.launch,.middle,.right,.release,.ancestors,.join,.observe] := by
  rcases c with ⟨_|_,_|_,_|_,_|_⟩ <;> kernel_rfl

theorem gate_pending (a b e : Bool) :
    ((setup a >>= fun q => middle q b) >>= fun r => attachRight r e).bind
      (fun t => t.lookup gate) = some (.pending [.resume]) := by
  cases a <;> cases b <;> cases e <;> kernel_rfl

theorem no_early_check (a b e : Bool) :
    ((((setup a >>= fun q => middle q b) >>= fun r => attachRight r e) >>= release) >>= resumed).bind
      (fun t => take t .inspectLog (obj 3)) = none := by
  cases a <;> cases b <;> cases e <;> kernel_rfl

end JsProof.Test262.ModuleOverlap.Queue
