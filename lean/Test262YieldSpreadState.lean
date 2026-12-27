import Test262YieldSpreadParse
import Test262YieldSpreadMachine
import Test262YieldSpreadOwner
import Test262PropertyHelper

/-!
The source exposes only fresh bindings and direct reads of own data properties. Every iterator response is a fresh ordinary object distinct from the spread result. Array branding is separate from possession of a length property.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldSpread
open Values Objects

structure State where
  data : Data
  slots : List (String × V)
  blocked : List String
  binding : Binding
  body : Body
  count : Nat
  status : Status := .start
  deriving Repr

def Setup.initial (s : Setup) : Option (Data × List (String × V)) := do
  let d : Data := {}
  let slots := s.reserved.toList.map fun x => (x,Objects.Value.undef)
  if let some (name,items) := s.array then
    let (i,t) ← d.array items
    return (t,(name,.object i) :: slots)
  return (d,slots)

def Program.prepare (p : Program) : Option State := do
  guard p.valid
  let (d,slots) ← p.setup.initial
  let (b,t) ← p.definition.home.install d.heap
  return {
    data := {d with heap := t}
    slots
    blocked := p.iterator :: p.setup.counter :: p.definition.home.names
    binding := b
    body := p.definition.body
    count := p.setup.start }

def State.launch (s : State) : Option State := do
  let h ← s.binding.select s.data.heap
  return {s with data := {s.data with heap := h}}

def State.lookup (s : State) (x : String) : Option V :=
  if s.body.counter == x then some (.primitive (.number (.ofNat s.count)))
  else Classes.lookup x s.slots

def State.assign (s : State) (declare : Bool) (x : String) (v : V) : Option State := do
  guard (!s.blocked.contains x && (s.lookup x).isNone == declare)
  if declare then return {s with slots := (x,v) :: s.slots}
  return {s with slots := s.slots.map fun p => if p.1 == x then (x,v) else p}

def Access.key : Access → Key
  | .field k => .string (units k)
  | .index i => Assign.indexKey i

def project (d : Data) : V → List Access → Option V
  | v,[] => some v
  | .object i,a :: tail => do
    let o ← d.heap.node i
    let .data v .. ← o.own a.key | none
    project d v tail
  | _,_ => none

def enumerable (o : Object) : Key → Bool
  | .symbol _ => false
  | .string k => (o.own (.string k)).any Descriptor.enumerable

def Term.eval (s : State) : Term → Option V
  | .datum v => some (.primitive v)
  | .read name path => do project s.data (← s.lookup name) path
  | .keyCount name path => do
    let .object i ← project s.data (← s.lookup name) path | none
    let o ← s.data.heap.node i
    let keys := o.ownKeys.filter (enumerable o)
    return .primitive (.number (.ofNat keys.length))

def Input.eval (s : State) : Input → Option (V × Data)
  | .term r => do return (← r.eval s,s.data)
  | .array items => do
    let (i,d) ← s.data.array items
    return (.object i,d)
  | .object items => do
    let (i,d) ← s.data.object items
    return (.object i,d)

def response (v : V) (done : Bool) : Object :=
  {properties := [(.string (units "value"),.fresh v),
    (.string (units "done"),.fresh (.primitive (.flag done)))]}

def State.record (s : State) (r : StepResult) : ObjectId × State :=
  let seg := r.segment
  let (i,h) := seg.data.heap.allocate (response seg.value seg.done)
  (i,{s with data := {seg.data with heap := h},status := seg.status,count := r.count})

def Driver.keep (s : State) (id : ObjectId) : Driver → Option State
  | .ignore => some s
  | .save declare x => s.assign declare x (.object id)

inductive Event where
  | next (argument : V) (id : ObjectId) (value : V) (done : Bool)
  | same (expected : Bool) (a b : V)
  | isArray (i : ObjectId)
  | compareArray (i j : ObjectId) (values : Cells)
  | absent (id : ObjectId) (key : Text)
  deriving Repr

def Probe.check (s : State) (p : Probe) : Option Event := do
  let i ← s.binding.probe s.data.heap p
  return .absent i p.key

def compareArray : Cells → Cells → Bool
  | [],[] => true
  | x :: xs,y :: ys => Test262.Properties.same x y && compareArray xs ys
  | _,_ => false

def Test.check (s : State) : Test → Option Event
  | .same expected a b => do
    let x ← a.eval s
    let y ← b.eval s
    guard (Test262.Properties.same x y == expected)
    return .same expected x y
  | .isArray a => do
    let .object i ← a.eval s | none
    guard (s.data.arrays.contains i)
    return .isArray i
  | .compareArray a b => do
    let .object i ← a.eval s | none
    let .object j ← b.eval s | none
    let xs ← s.data.dense i
    let ys ← s.data.dense j
    guard (YieldSpread.compareArray xs ys)
    return .compareArray i j xs
  | .absent p => p.check s
end JsProof.Test262.YieldSpread
