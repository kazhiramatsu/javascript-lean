import Test262ClassReturnState

/-!
SuperCall constructs the base with the derived new target before attempting
to bind this. Only the first successful binding runs the child field. A
second call keeps all base effects and fails at BindThisValue.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Derived
open Values Objects

def baseEffect (p : Parent) (id : ObjectId) (s : State) : Option State := do
  let s := if p.name.isSome then s.note .base else s
  let s ← if let some n := p.writes then do
    let h ← define s.env.h id "prop" (.fresh (numeric n))
    pure ((s.withHeap h).note (.writeProp n))
  else some s
  if let some name := p.increments then return (← s.increment name).2
  return s

def runBase (p : Parent) (s : State) : Option (ObjectId × State) := do
  let (id,h) := s.env.h.allocate {prototype := some s.child.proto}
  let after ← baseEffect p id (s.withHeap h)
  return (id,after)

def bindReceiver (field : Option String) (id : ObjectId) (s : State) : Option Outcome := do
  if s.self.isSome then return (.raised .repeated,s)
  let bound : State := {s with self := some id}
  let some counter := field | return (.normal,bound)
  let (n,after) ← bound.increment counter
  let h ← define after.env.h id "field" (.fresh (numeric n))
  return (.normal,(after.withHeap h).note (.field n))

def superCall (d : Definition) (s : State) : Option Outcome := do
  let entered := s.note .superCall
  let some p := d.parent | return (.raised .invalidBase,entered)
  let (id,after) ← runBase p entered
  bindReceiver d.field id after

def readThis (s : State) : Outcome :=
  let next := s.note .readThis
  match s.self with
  | none => (.raised .readThis,next)
  | some _ => (.normal,next)

def arrowKey (x : String) := Key.string ((bytes x).map Char.toNat)

def enter (c : Constructor) (s : State) : Option State := do
  let s := s.note .enter
  let some alias := c.arrow | return s
  let (id,h) := s.env.h.allocate {prototype := some functionPrototype}
  let first := (s.withHeap h)
  let bound := {first with arrow := some (alias,id)}
  match alias with
  | .variable _ => some bound
  | .property dest key =>
    guard (key != "next" && key != "return")
    let some (.iterator holder _) := s.variable dest | none
    let next ← define h holder key (.fresh (.object id))
    return bound.withHeap next

def invoke (d : Definition) (alias : Option String) (s : State) : Option Outcome := do
  if let some localName := alias then
    let some (.variable x,_) := s.arrow | none
    guard (localName == x)
  superCall d s

def evalReturn (s : State) (term : Term) : Option Outcome := do
  let s := s.note .returns
  match term with
  | .literal v => return (.returned (.primitive v),s)
  | .symbol => return (.returned (.symbol 0),s)
  | .self =>
    let next := s.note .readThis
    let some id := s.self | return (.raised .readThis,next)
    return (.returned (.object id),next)
  | .fresh target =>
    let (id,h) := s.env.h.allocate {prototype := some objectPrototype}
    let after := s.withHeap h
    let some dest := target | return (.returned (.object id),after)
    let some (.value _) := s.variable dest | none
    return (.returned (.object id),after.write dest (.value (.object id)))

def test (d : Definition) (s : State) (expected : ErrorKind) (access : Access) : Option Outcome := do
  let called := match access with
    | .readThis => some (readThis s)
    | .invokeSuper => superCall d s
  let some (.raised why,next) := called | none
  return (.normal,← next.expected why expected)

def execute (d : Definition) (s : State) : Op → Option Outcome
  | .returns value => evalReturn s value
  | .throwNull => some (.raised .nullThrown,s.note .throwNull)
  | .invoke alias => invoke d alias s
  | .increment name => do return (.normal,(← s.increment name).2)
  | .check name n => do
    let some (.counter value) := s.variable name | none
    return (.normal,← s.compare (numeric value) (numeric n))
  | .test expected access => test d s expected access

def executeAll (d : Definition) (s : State) : List Op → Option Outcome
  | [] => some (.normal,s)
  | op::tail => do
    let current ← execute d s op
    Outcome.continue current (fun next => executeAll d next tail)

theorem base_runs {p s id after} (ok : runBase p s = some (id,after)) :
    s.env.h.node id = none ∧
    ∃ h, s.env.h.allocate {prototype := some s.child.proto} = (id,h) ∧
      h.node id = some {prototype := some s.child.proto} ∧
      baseEffect p id (s.withHeap h) = some after := by
  rw [runBase] at ok
  obtain ⟨_,effects,ok⟩ := splitBind ok
  cases ok
  exact ⟨Heap.allocate_fresh s.env.h {prototype := some s.child.proto},_,rfl,
    Heap.node_allocate s.env.h {prototype := some s.child.proto},effects⟩

theorem second_fails {s : State} {first} (bound : s.self = some first)
    (field id) : bindReceiver field id s = some (.raised .repeated,s) := by
  unfold bindReceiver
  rw [bound]
  rfl

theorem super_after_base {d : Definition} {s parent id after first}
    (present : d.parent = some parent)
    (executed : runBase parent (s.note .superCall) = some (id,after))
    (bound : after.self = some first) :
    superCall d s = some (.raised .repeated,after) := by
  rw [superCall,present]
  change (do
    let (fresh,next) ← runBase parent (s.note .superCall)
    bindReceiver d.field fresh next) = _
  rw [executed]
  exact second_fails bound _ _

theorem null_super {d : Definition} (missing : d.parent = none) (s : State) :
    superCall d s = some (.raised .invalidBase,s.note .superCall) := by
  rw [superCall,missing]
  rfl
end JsProof.Test262.Classes.Derived
