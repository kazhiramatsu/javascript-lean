import Test262AsyncTicksPull

/-!
The promise chain installs its reactions before the prototype changes.
Promise.resolve(0) uses an ordinary primitive and cannot invoke the hook.
An own throwing getter is installed on the element promise alone. In that
case the catch on the async function promise sees the pristine prototype.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncTicks
open Values (Text)
open Async (Outcome unitResult)

inductive Mark where
  | work (event : Observation)
  | tick (label : Text)

def Mark.text (p : Program) : Mark → Option Text
  | .work event => event.text p
  | .tick label => some label

inductive Phase where
  | waiting (id : Nat) (done : Bool) (wait : Wait)
  | fulfilled
  | rejected
  | recovered
  deriving DecidableEq

structure Cursor where
  phase : Phase
  trace : List Mark
  remaining : List Text
  observed : Option (List Text) := none
  reports : List Async.Value := []

def Cursor.actual (p : Program) (s : Cursor) : List Text := s.trace.filterMap (Mark.text p)

def Cursor.record (s : Cursor) (phase : Phase) (events : List Observation) : Cursor :=
  {s with phase, trace := s.trace ++ events.map Mark.work}

def Cursor.pushed (s : Cursor) (p : Program) : Outcome :=
  .fulfilled (.scalar (.number (Values.Number.ofNat (s.actual p).length)))

structure World where
  cursor : Cursor
  tasks : Tasks

def competition : Nat → List Text → List Op
  | id,[] => [.alloc,.on id (.compare (id+1)),.alloc,.on (id+1) (.done (id+2))]
  | id,x :: xs => [.alloc,.on id (.tick x (id+1))] ++ competition (id+1) xs

def catcher (p : Program) (packet : Pull) : List Op :=
  match p.hook with
  | .inherited _ => []
  | .ownThrow _ => [.alloc,.on p.outer (.caught packet.fresh)]

def start (p : Program) (packet : Pull) : List Op :=
  let first : List Op := [.alloc,.settle 0 (.fulfilled zero)]
  let setup : List Op := [.alloc,.alloc,.settle p.payload (.fulfilled zero)]
  first ++ competition 0 p.ticks ++ setup ++ packet.ops ++ catcher p packet

def launch (p : Program) : Option World := do
  let packet ← pull p.mode p.hook p.payload (p.payload+1) false
  let tasks ← issue {} (start p packet)
  let start := Cursor.mk (.waiting (p.payload+1) false packet.wait)
    ((.before :: packet.events).map Mark.work) p.ticks none []
  return ⟨start,tasks⟩

abbrev Transition := Option (Cursor × List Op)

def tick (p : Program) (s : Cursor) (label : Text) (child : Nat) : Transition := do
  let l :: tail := s.remaining | none
  guard (label = l)
  let t := {s with remaining := tail, trace := s.trace ++ [.tick label]}
  return (t,[.settle child (t.pushed p)])

def compare (p : Program) (s : Cursor) (child : Nat) : Transition := do
  guard (s.remaining = [] ∧ s.observed = none)
  let actual := s.actual p
  let r := if actual = p.expected then unitResult else Outcome.rejected (.testError 0)
  return ({s with observed := some actual},[.settle child r])

def unwrap (p : Program) (s : Cursor) (id : Nat) (done : Bool) (r : Outcome) :
    Transition := do
  guard (s.phase = .waiting id done .unwrap)
  guard (r = if done then unitResult else .fulfilled zero)
  guard (initialWait p.mode p.hook done = .unwrap)
  return (s.record (.waiting id done .resume) [.unwrap done],[.settle id (ready id)])

def resume (p : Program) (s : Cursor) (fresh id : Nat) (done : Bool) (r : Outcome) :
    Transition := do
  if r.isRejection then
    guard (s.phase = .waiting id false .reject ∧ done = false ∧ r = error)
    guard (initialWait p.mode p.hook false = .reject)
    return (s.record .rejected [.rejected],[.settle p.outer error])
  guard (s.phase = .waiting id done .resume ∧ r = ready id)
  if done then
    return (s.record .fulfilled [.finished],[.settle p.outer unitResult])
  let next ← pull p.mode p.hook p.payload fresh true
  return (s.record (.waiting fresh true next.wait) (.body :: next.events),next.ops)

def recover (p : Program) (s : Cursor) (child : Nat) (r : Outcome) : Transition := do
  let .ownThrow _ := p.hook | none
  guard (s.phase = .rejected ∧ r = error)
  let t := s.record .recovered [.caught]
  return (t,[.settle child (t.pushed p)])

def dispatch (p : Program) (fresh : Nat) (s : Cursor) : Job → Transition
  | (.tick label child,.fulfilled _) => tick p s label child
  | (.compare child,.fulfilled _) => compare p s child
  | (.done child,.fulfilled v) | (.done child,.rejected v) =>
    some ({s with reports := s.reports ++ [v]},[.settle child unitResult])
  | (.unwrap id done,r) => unwrap p s id done r
  | (.resume id done,r) => resume p s fresh id done r
  | (.caught child,r) => recover p s child r
  | _ => none

def pop (s : World) : World := {s with tasks := {s.tasks with queue := s.tasks.queue.tail}}

def handle (p : Program) (s : World) (j : Job) : Option World := do
  let (t,ops) ← dispatch p s.tasks.fresh s.cursor j
  -- Array.push must leave an ordinary array with a valid length.
  guard ((t.actual p).length < 4294967296)
  return ⟨t,← issue s.tasks ops⟩

def engine (p : Program) : Reactions.Engine World Job :=
  ⟨fun s => s.tasks.queue,pop,handle p⟩

def Program.run (p : Program) (budget : Nat) : Option World := do
  (engine p).run (← launch p) budget

def terminal : Hook → Phase
  | .inherited _ => .fulfilled
  | .ownThrow _ => .recovered

def World.valid (p : Program) (s : World) : Prop :=
  s.cursor.phase = terminal p.hook ∧
  s.cursor.observed = some p.expected ∧ s.cursor.actual p = p.expected ∧
  s.cursor.reports = [Async.undef] ∧ s.cursor.remaining = [] ∧ s.tasks.unhandled = []

instance (p : Program) (s : World) : Decidable (s.valid p) := by
  unfold World.valid
  infer_instance

def Program.check (p : Program) : Bool :=
  (p.run (p.ticks.length + 6)).any (fun s => decide (s.valid p))

end JsProof.Test262.AsyncTicks
