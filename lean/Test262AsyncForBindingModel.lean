import Test262AsyncForBindingRead
import Test262Reaction

/-!
The iterator transports exactly one object through a direct array adapter
or a delegating async generator. The object has an identity in the binding
heap. The adapter's first object handle is linked to that identity. Later
iterator-result and exception handles are internal to the promise machine.
The only transfer across the two heaps checks the handle and done flag.

No mutation of the outer Array iterator and no own then property on the
payload are allowed. A getter called while binding the object is distinct
from a then getter, which would need a different Promise resolution path.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncForBinding
open Destructuring (Action State Cell)
open AsyncGen (Tag Fault)

def plain : Cell → Bool
  | .object props => (Destructuring.lookup (.name "then") props).isNone
  | _ => true

-- Direct RHS evaluation sees the loop head's bindings. The delegated
-- expression runs in the separately defined async generator.
def headScope (p : Program) : Action Unit :=
  if p.delegated then pure () else Destructuring.scope p.loop

def payload (s : State) (v : Destructuring.Value) : Option Nat := do
  let .standard := s.arrayMethod | none
  let .obj array := v | none
  let .array [.obj ref] ← Destructuring.lookup array s.heap | none
  let cell ← Destructuring.lookup ref s.heap
  guard (plain cell)
  return ref

def extract (v : Destructuring.Value) : Action Nat :=
  ⟨fun s => (payload s v).map fun ref => (.ok ref,{ s with locals := [] })⟩

def supply (p : Program) : Action Nat := do
  Destructuring.commands Destructuring.initial p.loop.setup
  headScope p
  let v ← Destructuring.expression "" p.loop.argument
  extract v

structure Input where
  ref : Nat
  data : State
  deriving Repr

def initial (p : Program) : Option Input := do
  let (.ok ref,data) ← (supply p).run (Destructuring.entryState p.loop) | none
  if !p.returns then
    guard (Destructuring.global data "iterCount" = some (.num 0))
  return ⟨ref,data⟩

-- The core uses the same non-scalar transport mechanism for all objects.
-- Neither its old pattern binder nor its old body interpreter is entered.
def carrier := AsyncGen.Item.object []

def protocol (p : Program) : AsyncGen.Program :=
  { form := p.form, pattern := .array [] none, items := [carrier],
    body := .ret, observer := p.observer, yields := none,
    outer := [], delegated := p.delegated }

def binding (p : Program) (helpers : Bool) (ref : Nat) : Action Unit := do
  Destructuring.scope p.loop
  Destructuring.bindValue p.loop.pattern (.obj ref)
  Destructuring.runBody helpers p.loop

abbrev Exit := Except Destructuring.Error Unit

def fault : Destructuring.Error → Option Fault
  | .test => some .testError
  | .reference => some .referenceError
  | .typeError => some .typeError
  | _ => none

def matchesExit (p : Program) (r : Exit) (d : State) : Bool :=
  match p.observer,r with
  | .count n,.ok () =>
    decide (Destructuring.global d "iterCount" = some (.num n))
  | .rejects expected,.error e => decide (fault e = some expected)
  | _,_ => false

def outside (d : State) := { d with locals := [] }

-- Additional comparisons occur only after the constructor check in the
-- rejection handler. The callback has no access to iteration locals.
def after (p : Program) (r : Exit) (d : State) : Option State := do
  if !matchesExit p r d then return outside d
  guard (p.after.all compareGlobal)
  let (.ok (),t) ← (Destructuring.commands (Destructuring.test false) p.after).run (outside d)
    | none
  return t

inductive Stage where
  | waiting
  | bound (completion : Exit) (post : State)
  | observed (completion : Exit) (post final : State)
  deriving Repr

structure World where
  start : Input
  core : AsyncGen.World
  stage : Stage := .waiting
  deriving Repr

def World.withCore (s : World) (op : Option AsyncGen.World) : Option World := do
  return { s with core := ← op }

def World.checks (s : World) : Nat :=
  s.core.host.trace.length +
    match s.stage with
    | .waiting => s.start.data.checks
    | .bound _ d => d.checks
    | .observed _ _ d => d.checks

def World.valid (p : Program) (s : World) : Bool :=
  match s.stage with
  | .observed r d _ => matchesExit p r d
  | _ => false

def launch (p : Program) : Option World := do
  let input ← initial p
  return { start := input, core := ← AsyncGen.launch (protocol p) }

-- A successful counted body schedules the next pull. An abrupt binding,
-- a body throw or an explicit return first awaits iterator closing.
def advance (p : Program) (core : AsyncGen.World) (d : State) : Exit → Option AsyncGen.World
  | .error e => do core.close (some (← fault e))
  | .ok () => do
    if p.returns then return ← core.close none
    let some (.num n) := Destructuring.global d "iterCount" | none
    guard (n = core.count+1)
    { core with count := n }.pull

def bindInput (p : Program) (helpers : Bool) (s : World) : Option World := do
  let .waiting := s.stage | none
  let (r,d) ← (binding p helpers s.start.ref).run s.start.data
  let c ← advance p s.core d r
  return { s with stage := .bound r d, core := c }

-- All successfully delivered comparison outcomes must correspond to the
-- completion with which the consumer left the loop.
def delivered (form : AsyncGen.Form) (c : AsyncGen.World) : Exit → Async.Outcome → Bool
  | .ok (), .fulfilled v =>
    match form,v with
    | .function,.scalar .undef => true
    | .generator,.object id => decide (c.result id = some ⟨Async.undef,true⟩)
    | _,_ => false
  | .error e,.rejected reason =>
    (fault e).isSome && decide (c.fault reason = fault e)
  | _,_ => false

-- An early return can reach a count observer without the usual final
-- increment. Never use the protocol counter in place of a missing or
-- different global in the source environment.
def countsAgree (p : Program) (c : AsyncGen.World) (d : State) : Exit → Bool
  | .ok () =>
    match p.observer with
    | .count _ => decide (Destructuring.global d "iterCount" = some (.num c.count))
    | _ => true
  | .error _ => true

def inspect (p : Program) (s : World) (dest : Nat) (r : Async.Outcome) : Option World := do
  let .bound completion post := s.stage | none
  guard (delivered p.form s.core completion r)
  guard (countsAgree p s.core post completion)
  let core ← AsyncGen.observe (s.core.push .inspect) dest p.observer r
  let final ← after p completion post
  return { s with core, stage := .observed completion post final }

end JsProof.Test262.AsyncForBinding
