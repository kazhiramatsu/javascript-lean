import Test262AsyncInterleavedQueue

/-!
Reaction jobs for a direct async call, the first request to an
async generator, and a for-await consumer. Each adoption installs its
forwarding pair by a separate job. Promise execution and all ordinary
subscriptions are delegated to the shared AsyncEdge store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Interleaved
/-- A direct async function resumes twice. The async generator client
also awaits its literal return operand before settling the request. -/
def simple (p : Program) (s : State) (id : Nat) (tag : Reaction) : Option Commands := do
  let generator := decide (p.flavor = Flavor.generator)
  guard (p.flavor = .pair ∨ p.flavor = .generator)
  match tag with
  | .first =>
    guard (s.status = .once)
    let t := appended s (if generator then text "await" else awaited 2)
    pure ⟨{t with status := .twice},[.alloc,.settle id success,.on id .afterSecond],none⟩
  | .afterSecond =>
    guard (s.status = .twice)
    if generator then
      pure ⟨{s with status := .returning},[.alloc,.settle id (number 0),.on id .returned],none⟩
    else
      pure ⟨{s with status := .done},[.settle 0 success],none⟩
  | .second =>
    let t := appended s (if generator then .number 2 else promised 2)
    pure ⟨t,[.settle 3 success],none⟩
  | .compare =>
    let r := if s.actual = p.expected then success else mismatch
    pure ⟨observed s,[.settle 4 r],none⟩
  | _ => none

def consume (s : State) (id count requestId : Nat) : Option Commands := do
  match count with
  | 0 =>
    guard (s.status = .last requestId)
    pure ⟨{s with status := .done},[.settle 0 success],none⟩
  | n+1 =>
    guard (s.status = .suspended (n+1) requestId)
    let t := appended s (awaited (n+1))
    let (stage,ops) := request n id
    pure ⟨{t with status := stage},ops,none⟩

def tick (p : Program) (s : State) (id count dest : Nat) : Commands :=
  let t := appended s (promised count)
  match count with
  | 0 =>
    let checker := notifyOps (decide (t.actual = p.expected)) id
    ⟨observed t,checker ++ [.settle dest success],none⟩
  | n+1 =>
    -- The handler returns the new child, so the previous destination
    -- must be resolved through a fresh adoption job.
    ⟨t,timerOps n id,some (id+1,dest)⟩

def report : Async.Outcome → List Async.Value
  | .fulfilled v | .rejected v => [v]

def instructions (p : Program) (s : State) (id : Nat) (j : Job) : Option Commands := do
  let (tag,q) := j
  match tag with
  | .first | .second | .afterSecond | .compare =>
    guard (q = success)
    simple p s id tag
  | .returned =>
    guard (s.status = .returning ∧ q = number 0)
    pure ⟨{s with status := .done},[.settle 0 (object 0)],none⟩
  | .yieldValue count requestId =>
    guard (s.status = .producing count requestId ∧ q = number count)
    pure ⟨{s with status := .suspended count requestId},[.settle requestId (object requestId)],none⟩
  | .consume count requestId =>
    guard (q = object requestId)
    consume s id count requestId
  | .tick count dest =>
    guard (q = number count)
    pure (tick p s id count dest)
  | .install child dest =>
    guard (q = success)
    pure ⟨s,[.alloc,.on child (.forward dest id)],none⟩
  | .forward dest ignored =>
    pure ⟨s,[.settle dest q,.settle ignored success],none⟩
  | .report dest =>
    pure ⟨{s with reports := s.reports ++ [report q]},[.settle dest success],none⟩

def appendAdoption (w : World) : Option (Nat × Nat) → World
  | none => w
  | some (child,parent) =>
    {w with tasks := {w.tasks with queue := w.tasks.queue ++
      [(Reaction.install child parent,success)]}}

def fire (p : Program) (s : World) (j : Job) : Option World := do
  let command ← instructions p s.data s.tasks.fresh j
  let t ← AsyncEdge.send s.tasks (some (command.state,command.jobs))
  pure (appendAdoption t command.adoption)

end JsProof.Test262.Interleaved
