
import Test262AsyncCloseModel
import Test262Reaction

/-! Every pull returns an ordinary iterator result, so the first resumption
is asynchronous. A callable return adds a second resumption unless it throws
synchronously. A pending return retains the current heap and subscribers. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncClose

inductive Job where
  | body
  | resume (prior : Exit)
  | inspect
  | report
  deriving Repr

structure World where
  h : Store
  tasks : Async.State Job := {}
  host : Async.Runtime := {}
  result : Option Exit := none
  jobs : Nat := 0
  marks : String := ""
  times : List Nat := []
  deriving Repr

def World.report (s : World) (x : Async.Value) : World :=
  { s with host := s.host.report x
           marks := s.marks ++ if x.truth then "F" else "D"
           times := s.times ++ [s.jobs] }

def World.check (s : World) (ok : Bool) : World :=
  { s with host := { (s.host.push (.check ok)) with checks := s.host.checks && ok }
           marks := s.marks ++ if ok then "S" else "E"
           times := s.times ++ [s.jobs] }

def World.settle (s : World) (id : Nat) (result : Async.Outcome) : Option World := do
  let tasks ← s.tasks.settle id result
  return { s with tasks }

def World.finish (s : World) (exit : Exit) : Option World := do
  let result ← Exit.result exit
  ({ s with result := some exit }).settle 0 result

def World.suspend (p : Program) (s : World) (prior : Exit) (x : Objects.Value) :
    Option World := do
  let result ← awaited p.property x
  let id := s.tasks.fresh
  let u ← match result with
    | none => some s.tasks.alloc
    | some r => do s.tasks.alloc.settle id (← encode r)
  let tasks ← u.subscribe id (.resume prior)
  return { s with tasks }

def runBody (p : Program) (s : World) : Option World := do
  let (pending,h) ← afterNext p s.h
  let t := { s with h }
  match pending with
  | .done result => t.finish result
  | .awaitResult prior v => t.suspend p prior v

def World.failed (s : World) : Option World := s.settle 2 (.rejected (.testError 13))

private def assertions (p : Program) (s : World) (outcome : Async.Outcome) :
    Option World := do
  let matchError := p.expected.matches outcome
  if !matchError then return ← (s.check false).failed
  let t := s.check true
  if t.h.extra.iterations != p.iterations then return ← (t.check false).failed
  let u := t.check true
  match p.writes with
  | none => u.settle 2 Async.unitResult
  | some n =>
    if u.h.extra.writes != n then return ← (u.check false).failed
    (u.check true).settle 2 Async.unitResult

def inspect (p : Program) (s : World) (outcome : Async.Outcome) : Option World :=
  match p.expected, outcome with
  | .success, .rejected reason => (s.report reason).settle 2 Async.unitResult
  | .success, .fulfilled _ => assertions p s outcome
  | _, .fulfilled _ => s.failed
  | _, .rejected _ => assertions p s outcome

def handle (p : Program) (s : World) : Async.Job Job → Option World
  | (.body,.fulfilled (.object 4)) => runBody p s
  | (.resume prior,r) => do s.finish (prefer prior (← decode r))
  | (.inspect,r) => inspect p s r
  | (.report,.fulfilled v) | (.report,.rejected v) =>
    (s.report v).settle 3 Async.unitResult
  | _ => none

def launch (p : Program) : Option World := do
  let h ← firstNext p
  let base : Async.State Job := {}
  let tasks ← base.alloc.alloc.settle 1 (.fulfilled (.object 4))
  let tasks ← tasks.subscribe 1 .body
  let tasks ← tasks.alloc.subscribe 0 .inspect
  let tasks ← tasks.alloc.subscribe 2 .report
  return { h, tasks }

def World.pop (s : World) : World :=
  { s with tasks := { s.tasks with queue := s.tasks.queue.tail }, jobs := s.jobs+1 }

def engine (p : Program) : Reactions.Engine World (Async.Job Job) :=
  ⟨fun s => s.tasks.queue,World.pop,handle p⟩

def step (p : Program) (s : World) := (engine p).step s

def drain (p : Program) (s : World) := (engine p).run s

def Program.run (p : Program) (fuel : Nat) : Option World := do
  drain p (← launch p) fuel

def World.observed (s : World) : Async.Runtime :=
  { s.host with promises := { unhandled := s.tasks.unhandled } }

def World.verdict (s : World) : Async.Verdict :=
  if s.tasks.queue.isEmpty then Async.verdict .normal s.observed else .active

end JsProof.Test262.AsyncClose
