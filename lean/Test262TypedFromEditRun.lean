import Test262TypedFromEditHeap

/-!
The iterator is consumed to completion before construction. The mapper
acts on the captured pair, mutates the destination first, and computes
the numeric addition. The ensuing Set reads the updated capacity.
The aliased case runs TypedArray.prototype.set on the literal first.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Capacity Witness)
open TypedStaticEdit (Image Painted Edited)
open TypedArrays.Static (Context Runs run End Ops)
open TypedArrays.Species (number)
open Iteration
open KeyedTable.Read (take word datum Reader)
open TypedCallback (Parts)
open IteratorResize.Read (nat)
open Assign (indexKey)
open TypedStaticGate (iteratorKey ordinary symbol)

open TypedStaticGate.Id (src ctor record iter next openIt typed fromFn list root customProto)

def changed (c : Change) (h : Memory) (x : Number) : Option Memory := do
  if x.strictEqual (.ofNat c.trigger) then
    let t ← h.extra.dest.edit c.next
    return emit {h with extra:={h.extra with dest:=t}} (.edited c.next)
  return h

def apply (q : Config) (h : Memory) (self : V) (args : List V) :
    Option (Outcome State V) := do
  let c ← q.change
  let [.primitive (.number x),_] := args | none
  let t ← changed c (emit h (.mapped self args)) x
  let y ← ObjectBox.numeric false x (.ofNat c.delta)
  return (.normal (.primitive (.number y)),t)

def attempt (q : Config) (le : Bool) (f : ObjectId) (self : V)
    (args : List V) (h : Memory) : Option (Outcome State V) := do
  if f = mapperId then return ← apply q h self args
  guard (args = [])
  if f = (if q.source = .array then openIt else typedOpen) ∧ self = .object src then
    return ← opened q le h
  guard (f = next ∧ self = .object iter)
  advanced q le h

def call (q : Config) (le : Bool) : Calls State := fun f self args h =>
  (attempt q le f self args h).getD (unsupported h)

def construct (q : Config) (h : Memory) (fn : ObjectId) (args : List V) :
    Option (Outcome State V) := do
  guard (fn = ctor)
  return (.normal (.object q.target),emit h (.built args))

def Config.slots (q : Config) (le : Bool) : TypedArrays.Slots := fun i =>
  if i = q.target then some (q.layout le).view else none

def load (h : Memory) : TypedArrays.Observe := fun _ => h.extra.dest.capacity

def saved (h : Memory) (t : Image) (k : Nat) (v : V) :=
  emit {h with extra:={h.extra with dest:=t}} (.written k v t.capacity)

def put (q : Config) (le : Bool) (h : Memory) (id : ObjectId) (k : Nat) (v : V) :
    Option (Outcome State Unit) := do
  guard (decide (id = q.target))
  let .primitive (.number x) := v | none
  let t ← h.extra.dest.paint (q.layout le) k (.number x)
  return (.normal (),saved h t k v)

def ops (q : Config) (le : Bool) : Ops State where
  hooks := ⟨call q le,fun _ i => decide (i = openIt ∨ i = typedOpen ∨ i = next ∨ i = mapperId)⟩
  constructor _ i := decide (i = ctor)
  construct := construct q
  slots _ := q.slots le
  load := load
  length _ _ := none
  put := put q le

def setup (p : Program) (le : Bool) : TypedArrays.Transfer.Ops State where
  has := TypedArrays.Transfer.branded (p.config.slots le)
  info h := TypedArrays.Transfer.inspect (p.config.slots le) (load h)
  calls := call p.config le
  toNumber h v := match v with
    | .primitive .undef => some (.normal .nan,h)
    | .primitive (.number n) => some (.normal n,h)
    | _ => none
  box h v := match v with
    | .object i => some (.normal i,h)
    | _ => none
  put := put p.config le
  copy _ _ _ _ _ := none

def context (p : Program) : TypedArrays.Transfer.Context :=
  ⟨.object p.config.target,.object list,.undef⟩

def prepare (p : Program) (le : Bool) : Option (Image × Image) := do
  match p.src with
  | .array => return (p.zero,p.empty)
  | .typed =>
    let z ← run p.build.context (ops p.build le) 40 (initial p.build p.empty p.empty) .start
    guard (decide (z.phase = .result ∧ z.status = .normal (.object p.build.target) ∧
      z.heap.extra.bad = false))
    return (p.zero,z.heap.extra.dest)
  | .same =>
    let z ← TypedArrays.Transfer.run (context p) (setup p le) 32
      (initial p.config p.zero p.empty) .start
    guard (decide (z.phase = .result ∧ z.status = .normal ∧ z.heap.extra.bad = false))
    return (z.heap.extra.dest,p.empty)

def invoke (p : Program) (le : Bool) (a b : Image) :=
  run p.config.context (ops p.config le) 40 (initial p.config a b) .start
end JsProof.Test262.TypedFromEdit
