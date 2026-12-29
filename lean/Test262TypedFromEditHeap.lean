import Test262TypedFromEditRead
import Test262TypedStaticEditStore
import Test262TypedStaticGateRealm
import Test262IteratorPlanRealm
import ObjectIteratorIndexedView

/-!
Static method and iterator projection. The typed source is either an
independent immutable image for this operation or the destination
itself. The source object is never silently changed to a plain array.
Calls after constructor invocation observe the current destination.
-/
set_option Elab.async false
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
open Assign (indexKey)
open TypedStaticGate (iteratorKey ordinary symbol)

open TypedStaticGate.Id (src ctor record iter next openIt typed fromFn list root customProto)
open TypedStaticEdit (fresh)
open Indexed (Cursor)

def mapperId := TypedStaticGate.Id.fresh
def fromCall := mapperId + 1
def setFn := fromCall + 1
def functionParent := setFn + 1
def iteratorParent := functionParent + 1
def typedOpen := iteratorParent + 1
def concreteParent := typedOpen + 1

structure Change where
  trigger : Nat
  delta : Nat
  next : Option Nat

structure Config where
  source : Source
  values : List Nat
  count : Option Nat
  change : Option Change

def Config.target (q : Config) := if q.source = .same then src else record
def Config.layout (q : Config) (le : Bool) : TypedArrayWrite.Layout :=
  ⟨q.target,⟨.int8,0,0,q.count⟩,le⟩
def Config.other (q : Config) (le : Bool) : TypedArrayWrite.Layout :=
  ⟨src,⟨.int8,0,0,some q.values.length⟩,le⟩
def Config.args (q : Config) :=
  TypedArrays.Static.Input.from (.object src) (if q.change.isSome then .object mapperId else .undef)
    .undef symbol
def Config.context (q : Config) : Context := ⟨.object ctor,q.args⟩

def Program.build (p : Program) : Config := ⟨.array,p.values,some p.values.length,none⟩
def Program.config (p : Program) : Config :=
  ⟨p.src,p.values,if p.maximum.isSome then none else some p.start,
    some ⟨p.trigger,p.delta,p.change⟩⟩
def Program.zero (p : Program) : Image := fresh p.start (p.maximum.getD p.start)
def Program.empty (p : Program) : Image := fresh p.values.length p.values.length

inductive Event where
  | opened
  | advanced (v : Option V)
  | built (args : List V)
  | mapped (self : V) (args : List V)
  | edited (newLength : Option Nat)
  | written (i : Nat) (x : V) (capacity : Capacity)
  deriving DecidableEq

structure State where
  dest : Image
  input : Image
  cursor : Cursor := ⟨none,.value,0⟩
  events : List Event := []
  bad : Bool := false

abbrev Memory := Heap State

def emit (h : Memory) (e : Event) : Memory :=
  {h with extra:={h.extra with events:=e::h.extra.events}}

def unsupported (h : Memory) : Outcome State V :=
  (.typeError,{h with extra:={h.extra with bad:=true}})

def literal (xs : List Nat) :=
  Arrays.build (some TypedStaticGate.Id.arrayProto) xs.length (xs.map (fun i => some (number i)))

def typedObject : Object := {prototype:=some concreteParent}
def shared : Object :=
  {prototype:=some root,properties:=[
    (iteratorKey,.data (.object typedOpen) true false true),
    (key "set",.data (.object setFn) true false true)]}

def initial (q : Config) (a b : Image) : Memory :=
  let arg := literal q.values
  let source := if q.source = .array then arg else typedObject
  let h := (TypedStaticGate.initial .empty).nodes
  let h := ((h.set src source).set record typedObject).set list arg
  let h := (h.set customProto shared).set fromFn {prototype:=some functionParent}
  let h := h.set iter {prototype:=some iteratorParent}
  let functions := ordinary.put (key "call") (.data (.object fromCall) true false true)
  let holder := ordinary.put IteratorObjects.nextKey (.data (.object next) true false true)
  ⟨h ++ [ordinary,ordinary,ordinary,functions,holder,ordinary,{prototype:=some customProto}],⟨a,b,⟨none,.value,0⟩,[],false⟩⟩

def snapshot (q : Config) (le : Bool) (h : Memory) : TypedArrayIndex.Snapshot :=
  match q.source with
  | .same => h.extra.dest.snap (q.layout le)
  | _ => h.extra.input.snap (q.other le)

def advance (q : Config) (le : Bool) (h : Memory) : Option (Indexed.Answer State) :=
  let w := Indexed.World.mk h h.extra.cursor
  let proto : Indexed.Layout := ⟨root,TypedStaticGate.Id.arrayProto⟩
  match q.source with
  | .array => Indexed.next (Indexed.plain proto) w
  | _ => do
    let a := snapshot q le h
    let .normal answer ← Indexed.viewNext proto a.record (fun i => some (a.value i)) w | none
    return answer

def opened (q : Config) (le : Bool) (h : Memory) : Option (Outcome State V) := do
  if q.source ≠ .array then
    let a := snapshot q le h
    let .normal _ := TypedArrays.validate
      (fun i => if i = src then some a.record.view else none)
      (fun _ => a.record.capacity) (.object src) | none
  let t := {h with extra:={h.extra with cursor:=⟨some src,.value,0⟩}}
  return (.normal (.object iter),emit t .opened)

def advanced (q : Config) (le : Bool) (h : Memory) : Option (Outcome State V) := do
  let (i,t) ← advance q le h
  let .primitive (.flag done) ← IteratorPlan.staticRead t.heap i IteratorResult.doneKey | none
  let item ← IteratorPlan.staticRead t.heap i IteratorResult.valueKey
  let u := {t.heap with extra:={t.heap.extra with cursor:=t.cursor}}
  return (.normal (.object i),emit u (.advanced (if done then none else some item)))

theorem lookup (p : Program) (a b : Image) (fn : Calls State) :
    let h := initial p.config a b
    Get fn h typed (key "from") (.object typed) h.nodes.length (.normal (.object fromFn),h) ∧
    Get fn h fromFn (key "call") (.object fromFn) h.nodes.length (.normal (.object fromCall),h) :=
  ⟨get_iff.mpr rfl,get_iff.mpr rfl⟩

theorem set_lookup (p : Program) (a b : Image) (fn : Calls State) (same : p.src = .same) :
    let h := initial p.config a b
    Get fn h src (key "set") (.object src) h.nodes.length (.normal (.object setFn),h) := by
  unfold Program.config
  rw [same]
  exact get_iff.mpr rfl
end JsProof.Test262.TypedFromEdit
