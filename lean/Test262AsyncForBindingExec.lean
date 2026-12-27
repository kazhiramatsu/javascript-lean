import Test262AsyncForBindingModel

/-!
The shared machine performs all adapter, yield*, close and promise jobs.
Only the two resumptions that enter the binding, and the observer, use
this profile's evaluator. All routes consume a single FIFO head.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForBinding
open AsyncGen (Tag)
abbrev Job := Async.Job Tag

def acceptItem (p : Program) (helpers : Bool) (s : World)
    (result : AsyncGen.IteratorResult) : Option AsyncGen.Item → Option World
  | some (.object []) => do
    guard (result = ⟨.object 0,false⟩)
    bindInput p helpers s
  | none => do
    guard (result = ⟨Async.undef,true⟩)
    let .bound (.ok ()) _ := s.stage | none
    guard (!p.returns)
    s.withCore (s.core.finish p.form none)
  | _ => none

def receive (p : Program) (helpers : Bool) (s : World) (direct : Option Nat)
    (item : Option AsyncGen.Item) (outcome : Async.Outcome) : Option World := do
  let .fulfilled (.object obj) := outcome | none
  guard (s.core.phase = .executing)
  let result ← s.core.result obj
  guard (result.done = item.isNone)
  match direct with
  | some id => guard (!p.delegated ∧ obj = id ∧ s.core.stream = .direct)
  | none =>
    guard (p.delegated ∧ s.core.stream = if result.done then .completed else .suspendedYield)
  acceptItem p helpers { s with core := s.core.push .resume } result item

def handle (p : Program) (helpers : Bool) (s : World) (job : Job) : Option World :=
  match job.1 with
  | .resume result item => receive p helpers s (some result) item job.2
  | .receive item => receive p helpers s none item job.2
  | .inspect dest => inspect p s dest job.2
  | _ => s.withCore (AsyncGen.handle (protocol p) s.core job)

def pop (s : World) : World :=
  { s with core := { s.core with tasks := { s.core.tasks with queue := s.core.tasks.queue.tail } } }

def engine (p : Program) (helpers : Bool) : Reactions.Engine World Job :=
  ⟨fun s => s.core.tasks.queue,pop,handle p helpers⟩

def Program.run (p : Program) (helpers : Bool) (budget : Nat) : Option World := do
  (engine p helpers).run (← launch p) budget

def Program.check (p : Program) (helpers : Bool) : Bool :=
  (p.run helpers 8).any (fun s => s.valid p && decide (s.core.verdict = .complete))

-- Only the form of the consumer matters to forwarded jobs. In particular
-- the placeholder pattern, body, observer and outer names cannot run.
def forwarded : Tag → Bool
  | .resume .. | .receive .. | .inspect .. => false
  | _ => true

theorem forward_irrelevant {p q : AsyncGen.Program} (same : p.form = q.form)
    (s : AsyncGen.World) {k : Tag} (r : Async.Outcome) (ok : forwarded k = true) :
    AsyncGen.handle p s (k,r) = AsyncGen.handle q s (k,r) := by
  cases p
  cases q
  dsimp only at same
  cases same
  cases k <;> cases ok <;> cases r <;> first | rfl | (rename_i v; cases v <;>
    first | rfl | (rename_i d; cases d <;> rfl))

end JsProof.Test262.AsyncForBinding
