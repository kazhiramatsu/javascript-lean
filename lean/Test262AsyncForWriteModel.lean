import Test262AsyncForWriteRead

/-!
The adapter takes one element of an ordinary dense outer array. It carries
the actual primitive or one fresh handle bound to the referenced object in
the assignment heap. No thenable assimilation or overridden array iterator
is admitted. The write, checks and possible exception use the original heap.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForWrite
open Destructuring (State)
open AsyncForBinding (fault delivered)

abbrev Exit := Except Destructuring.Error Unit
abbrev Job := Async.Job AsyncGen.Tag

structure Input where
  value : Destructuring.Value
  data : State
  outer : Option Destructuring.Value
  deriving Repr

def safe (d : State) : Destructuring.Value → Bool
  | .obj ref => (Destructuring.lookup ref d.heap).any AsyncForBinding.plain
  | .num n => decide (n ≤ 9007199254740991)
  | _ => true

def payload (d : State) (v : Destructuring.Value) : Option Destructuring.Value := do
  let .standard := d.arrayMethod | none
  let .obj id := v | none
  let .array [item] ← Destructuring.lookup id d.heap | none
  guard (safe d item)
  return item

def allowed (p : Program) (strict helpers : Bool) : Bool :=
  !(strict && p.sloppyOnly) && (!p.helper || helpers)

-- A non-arrow function has its own mutable arguments binding. The
-- admissible references are direct assignment targets and comparisons
-- with primitives. Its initial object is therefore an opaque fresh id.
def enter (localSlot : Bool) (s : State) : State :=
  if localSlot then
    { s with globals := ("arguments",.obj s.nextId) :: s.globals, nextId := s.nextId+1 }
  else s

def clear : List (String × Destructuring.Value) → List (String × Destructuring.Value)
  | [] => []
  | (x,v) :: rest => if x = "arguments" then clear rest else (x,v) :: clear rest

def outside (localSlot : Bool) (outer : Option Destructuring.Value) (s : State) : State :=
  if localSlot then
    { s with globals := match outer with
      | some v => ("arguments",v) :: clear s.globals
      | none => clear s.globals }
  else s

def initial (p : Program) (strict helpers : Bool) : Option Input := do
  guard (allowed p strict helpers)
  let (.ok (),s) ← (Destructuring.commands Destructuring.Write.declaration p.loop.setup).run
    (Destructuring.Write.begin p.loop) | none
  let (.ok array,d) ← (Destructuring.expression "" p.loop.argument).run (enter p.argumentsSlot s) | none
  guard (Destructuring.global d "iterCount" = some (.num 0))
  let item ← payload d array
  return ⟨item,d,Destructuring.global s "arguments"⟩

def transport : Destructuring.Value → AsyncGen.Item
  | .undef => .scalar .undef
  | .null => .scalar .null
  | .flag b => .scalar (.flag b)
  | .num n => .scalar (.number (Values.Number.ofNat n))
  | .str s => .scalar (.text s)
  | _ => AsyncForBinding.carrier

def wire (v : Destructuring.Value) : Async.Value :=
  match transport v with
  | .scalar d => .scalar d
  | _ => .object 0

def protocol (p : Program) (v : Destructuring.Value) : AsyncGen.Program :=
  { form := p.form, pattern := .array [] none, items := [transport v],
    body := .ret, observer := .count 0, yields := none, outer := [] }

-- handled values must satisfy the actual callback shape before a passing
-- verdict is possible. The handler for an unexpected fulfillment calls
-- $DONE(message) instead of checking its argument.
def Listener.action (r : Async.Outcome) : Listener → AsyncGen.Observer
  | .count n | .countOnly n => .count n
  | .rejection message => .rejectsAfter 0 .testError message
  | .rejects message expected =>
    if r.isRejection then .rejects expected else .rejectsAfter 0 expected message

-- With no rejection callback, an incoming rejection is forwarded to
-- the result capability. A rejection handler checking only variables
-- performs no extra constructor assertion.
def Listener.notify (s : AsyncGen.World) (dest : Nat) (r : Async.Outcome)
    (client : Listener) : Option AsyncGen.World :=
  match client, r with
  | .countOnly _, .rejected reason => s.settle dest (.rejected reason)
  | .rejection _, .rejected _ => s.settle dest Async.unitResult
  | _,_ => AsyncGen.observe s dest (client.action r) r

def Listener.matches (d : State) (r : Exit) : Listener → Bool
  | .count n | .countOnly n =>
    match r with
    | .ok () => decide (Destructuring.global d "iterCount" = some (.num n))
    | _ => false
  | .rejection _ =>
    match r with
    | .error _ => true
    | _ => false
  | .rejects _ expected =>
    match r with
    | .error e => decide (fault e = some expected)
    | _ => false

def observePost (obs : Observer) (d : State) (r : Async.Outcome) : Option State := do
  let wantsError := match obs.listener with | .rejects .. | .rejection .. => true | _ => false
  if wantsError != r.isRejection then return d
  guard (obs.checks.all extra)
  let (.ok (),t) ← (Destructuring.commands (Destructuring.Write.observe false) obs.checks).run d
    | none
  return t

inductive Stage where
  | waiting
  | written (completion : Exit) (post : State)
  | observed (completion : Exit) (post final : State)
  deriving Repr

structure World where
  start : Input
  core : AsyncGen.World
  stage : Stage := .waiting
  deriving Repr

def World.checks (s : World) : Nat :=
  s.core.host.trace.length +
    match s.stage with
    | .waiting => s.start.data.checks
    | .written _ d | .observed _ _ d => d.checks

-- The original returned promise is the first allocated request. Check
-- its retained result independently of the promise callback.
def World.response (s : World) (form : AsyncGen.Form) (r : Exit) : Bool :=
  match s.core.tasks.lookup 0 with
  | some (.settled result) => delivered form s.core r result
  | _ => false

def World.valid (p : Program) (s : World) : Bool :=
  match s.stage with
  | .observed r d _ => p.observer.listener.matches d r && s.response p.form r
  | _ => false

def launch (strict helpers : Bool) (p : Program) : Option World := do
  let start ← initial p strict helpers
  return { start, core := ← AsyncGen.launch (protocol p start.value) }

def advance (c : AsyncGen.World) (d : State) : Exit → Option AsyncGen.World
  | .error e => do c.close (some (← fault e))
  | .ok () => do
    guard (Destructuring.global d "iterCount" = some (.num (c.count+1)))
    { c with count := c.count+1 }.pull

-- The key grammar permits only non-index, string-valued names. Every
-- comparison is an actual harness check in enumeration order.
def names : List Destructuring.Key → List String → Destructuring.Action Unit
  | [],[] => pure ()
  | k :: ks,x :: xs => do
    Destructuring.checked (decide (k = .name x))
    names ks xs
  | _,_ => Destructuring.unsupported

def named (plan : Names) : Destructuring.Action Unit := do
  let (_,fields) ← Destructuring.Write.objectFields plan.source
  let keys := fields.map Prod.fst
  Destructuring.checked (decide (keys.length = plan.keys.length))
  names keys plan.keys

def countBody (p : Program) : Destructuring.Action Unit := do
  if let some plan := p.names then named plan
  Destructuring.test false (.bump "iterCount")

def iteration (strict helpers : Bool) (p : Program) (v : Destructuring.Value) :
    Destructuring.Action Unit := do
  Destructuring.Write.iteration strict helpers p.loop v
  countBody p

def resume (strict helpers : Bool) (p : Program) (s : World)
    (id : Nat) (reply : Async.Outcome) : Option World := do
  guard (s.core.phase = .executing ∧ s.core.stream = .direct)
  guard (reply = .fulfilled (.object id))
  guard (s.core.result id = some ⟨wire s.start.value,false⟩)
  let .waiting := s.stage | none
  let (r,d) ← (iteration strict helpers p s.start.value).run s.start.data
  let c ← advance (s.core.push .resume) d r
  return { s with stage := .written r d, core := c }

def inspect (p : Program) (s : World) (dest : Nat) (result : Async.Outcome) : Option World := do
  let .written r d := s.stage | none
  guard (delivered p.form s.core r result)
  if let .ok () := r then
    guard (Destructuring.global d "iterCount" = some (.num s.core.count))
  let final ← observePost p.observer (outside p.argumentsSlot s.start.outer d) result
  let core ← p.observer.listener.notify (s.core.push .inspect) dest result
  return { s with core, stage := .observed r d final }

-- Only direct adapter, exhaustion, close and done jobs are delegated.
-- The empty pattern and placeholder body in protocol never execute.
def forward (p : Program) (s : World) (j : Job) : Option World := do
  let core ← AsyncGen.handle (protocol p s.start.value) s.core j
  return { s with core }

def handle (strict helpers : Bool) (p : Program) (s : World) (j : Job) : Option World :=
  match j.1 with
  | .resume id (some _) => resume strict helpers p s id j.2
  | .inspect dest => inspect p s dest j.2
  | .unwrap .. | .resume _ none | .closed .. | .done .. => forward p s j
  | _ => none

def pop (s : World) : World :=
  { s with core := { s.core with tasks := { s.core.tasks with queue := s.core.tasks.queue.tail } } }

def engine (strict helpers : Bool) (p : Program) : Reactions.Engine World Job :=
  ⟨fun s => s.core.tasks.queue,pop,handle strict helpers p⟩

def Program.run (p : Program) (strict helpers : Bool) (budget : Nat) : Option World := do
  (engine strict helpers p).run (← launch strict helpers p) budget

def Program.check (p : Program) (strict helpers : Bool) : Bool :=
  (p.run strict helpers 6).any (fun s => s.valid p && decide (s.core.verdict = .complete))

def Program.all (p : Program) (modes : Destructuring.Write.Modes) (helpers : Bool) : Bool :=
  match modes with
  | .both => p.check false helpers && p.check true helpers
  | .strict => p.check true helpers
  | .sloppy => p.check false helpers

end JsProof.Test262.AsyncForWrite
