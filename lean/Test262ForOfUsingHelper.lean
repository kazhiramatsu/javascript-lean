import Test262ForOfUsingPost

/-!
The pinned asyncHelpers.js profile. A rejected async function
returns a native promise. throwsAsync relays its outcome, subscribes
the constructor test and resolves another promise by adoption.
asyncTest sends zero arguments to the host only on fulfillment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Using
inductive Reaction where
  | relay | install | inspect | forward | resume | report
  deriving DecidableEq

abbrev Job := Async.Job Reaction
abbrev Tasks := Async.State Reaction

structure Host where
  tasks : Tasks
  reports : List (List Async.Value) := []

def reference : Async.Outcome := .rejected (.object 1)
def mismatch : Async.Outcome := .rejected (.testError 0)

def callback (h : Lexical.Memory) (old : Lexical.Environment) : Option Async.Outcome := do
  let (result,_,_) ← head h old
  match result with
  | .referenceError => pure reference
  | .normal _ => pure success

/-- Promise slots in allocation order. The .then calls allocate their
own ignored children. They must fulfill as well. -/
def mainId := 0
def outerId := 1
def subjectId := 2
def carrierId := 3
def firstChild := 4
def checkedId := 5
def finalChild := 6
def adoptionChild := 7

def start (result : Async.Outcome) : Option Tasks := do
  let s : Tasks := {}
  s.alloc.alloc.alloc.settle subjectId result

def install (t : Tasks) : Option Host := do
  let t ← t.alloc.alloc.subscribe subjectId .relay
  let t ← t.alloc.subscribe carrierId .inspect
  -- The executor resolves its outer promise with the checker's result.
  -- The install job is an explicit native thenable adoption step, with
  -- no user-supplied then method or synchronous inspection of its state.
  let t := {t with queue := t.queue ++ [(Reaction.install,success)]}
  let t ← t.subscribe outerId .resume
  let t ← t.alloc.subscribe mainId .report
  pure ⟨t,[]⟩

def launch (result : Async.Outcome) := (start result).bind install

def matchesReference : Async.Outcome → Bool
  | .rejected (.object n) => decide (n = 1)
  | _ => false

def output : Async.Outcome → List Async.Value
  | .fulfilled _ => []
  | .rejected reason => [reason]

def reaction (t : Tasks) : Job → Option Tasks
  | (.relay,q) => do
    let t ← t.settle carrierId q
    t.settle firstChild success
  | (.install,_) => t.alloc.subscribe checkedId .forward
  | (.inspect,q) =>
    t.settle checkedId (if matchesReference q then success else mismatch)
  | (.forward,q) => do
    let t ← t.settle outerId q
    t.settle adoptionChild success
  | (.resume,q) => t.settle mainId q
  | (.report,_) => t.settle finalChild success

def deliver (s : Host) (j : Job) : Option Host := do
  let t ← reaction s.tasks j
  let reports := match j with
    | (.report,q) => s.reports ++ [output q]
    | _ => s.reports
  pure ⟨t,reports⟩

def host : Reactions.Engine Host Job :=
  ⟨fun s => s.tasks.queue,
   fun s => {s with tasks := {s.tasks with queue := s.tasks.queue.tail}},
   deliver⟩

def expected (subject check : Async.Outcome) : List Job :=
  [(.relay,subject),(.install,success),(.inspect,subject),
   (.forward,check),(.resume,check),(.report,check)]

def result (subject : Async.Outcome) : Option Host := do
  host.run (← launch subject) 6

end JsProof.Test262.ForOf.Using
