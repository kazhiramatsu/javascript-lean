import Test262IteratorBuildRead

/-!
Only the prototype edges and properties accessible to this fragment
are retained. The array and generator iterator methods are inherited.
A primitive nonconstructor selects a fresh array. Object called by
Construct with no arguments creates an ordinary object.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuild
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)

namespace Id
def root := 0
def arrayProto := 1
def customProto := 2
def objectCtor := 3
def arrayCtor := 4
def ctor := 5
def openIt := 6
def next := 7
def items := 8
def generatorProto := 9
end Id

structure State where
  thisVal : V := .undef
  args : Option ObjectId := none
  count : Number := .ofNat 0
  active : Option ObjectId := none
  remaining : List V := []
  unsupported : Bool := false

abbrev Memory := Heap State

def plain : Object := {prototype:=some Id.root}

def customInstance : Object := {prototype:=some Id.customProto}

def constructor (proto : ObjectId) :=
  plain.put (key "prototype") (.data (.object proto) (proto == Id.customProto) false false)

def inherited (o : Object) (fn : ObjectId) :=
  o.put (key "constructor") (.data (.object fn) true false true)

def intrinsic (o : Object) :=
  o.put iteratorKey (.data (.object Id.openIt) true false true)

def array (n : Nat) := Arrays.build (some Id.arrayProto) n []

def Program.input : Program → Object
  | .forward n .. => plain.put lengthKey (.fresh (ArrayFrom.index n))
  | .custom .. => plain.put iteratorKey (.fresh (.object Id.openIt))
  | .replace true .. => {prototype:=some Id.generatorProto}
  | .replace false _ x _ =>
    (plain.put (indexKey 0) (.fresh (ArrayFrom.index x))).put lengthKey (.fresh (ArrayFrom.index 1))
  | .emptyObject | .fallback _ => array 0

def Program.state : Program → State
  | .custom count .. => {count}
  | .replace true _ x _ => {remaining:=[ArrayFrom.index x]}
  | _ => {}

def initial (p : Program) : Memory :=
  let root := inherited {} Id.objectCtor
  let arrayProto := intrinsic (inherited (Arrays.build (some Id.root) 0 []) Id.arrayCtor)
  let gen := intrinsic (plain.put nextKey (.data (.object Id.next) true false true))
  ⟨[root,arrayProto,inherited plain Id.ctor,constructor Id.root,constructor Id.arrayProto,
    constructor Id.customProto,plain,plain,p.input,gen],p.state⟩

def Program.ctor : Program → V
  | .emptyObject => .object Id.objectCtor
  | .fallback _ => .primitive .null
  | _ => .object Id.ctor

def Program.context (p : Program) : ArrayFrom.Context where
  constructor := p.ctor
  items := .object Id.items
  symbol := Symbols.Constant.iterator.id

def layout : Indexed.Layout := ⟨Id.root,Id.arrayProto⟩

def unsupported (h : Memory) : Outcome State V :=
  (.typeError,{h with extra:={h.extra with unsupported:=true}})

def openIt (p : Program) (h : Memory) : Outcome State V :=
  let (i,t) := match p with
    | .replace true .. => (Id.items,h)
    | .custom .. => h.allocate (plain.put nextKey (.fresh (.object Id.next)))
    | _ => h.allocate (plain.put nextKey (.data (.object Id.next) true false true))
  (.normal (.object i),{t with extra:={t.extra with active:=some i}})

def nextYield (h : Memory) : Outcome State V :=
  let (x,xs) := Series.ask h.extra.remaining .next
  let (i,t) := IteratorResult.create h Id.root (x.getD .undef) x.isNone
  (.normal (.object i),{t with extra:={t.extra with remaining:=xs}})

def next (p : Program) (h : Memory) : Outcome State V :=
  match p with
  | .custom .. =>
    let (i,t) := h.allocate (plain.put doneKey (.fresh (flag true)))
    (.normal (.object i),t)
  | .replace true .. => nextYield h
  | .emptyObject | .fallback _ =>
    match Indexed.resume25 layout (Indexed.start h Id.items .value) with
    | some (i,t) => if t.cursor.source.isNone then (.normal (.object i),t.heap) else unsupported h
    | none => unsupported h
  | _ => unsupported h

def invoke (p : Program) : Calls State := fun fn self args h =>
  if fn = Id.openIt ∧ self = .object Id.items ∧ args = [] then openIt p h
  else if fn = Id.next ∧ h.extra.active.map Value.object = some self ∧ args = [] then next p h
  else unsupported h

def hooks (p : Program) : Hooks State where
  call := invoke p
  callable _ fn := decide (fn = Id.openIt ∨ fn = Id.next)

theorem own_source (p : Program) :
    (initial p).node Id.items = some p.input := rfl

theorem generator_self (h : Memory) (seed x y) :
    (openIt (.replace true seed x y) h).1 = .normal (.object Id.items) := rfl

theorem yield_ready {x xs} {h : Memory} (ready : h.extra.remaining = x::xs) :
    let i := h.nodes.length
    let t := (nextYield h).2
    (nextYield h).1 = .normal (.object i) ∧
    t.node i = some (IteratorResult.object Id.root x false) ∧ t.extra.remaining = xs := by
  simp only [nextYield,ready,Series.ask]
  exact ⟨rfl,Heap.node_allocate ..,True.intro⟩

theorem yield_empty {h : Memory} (done : h.extra.remaining = []) :
    (nextYield h).2.node h.nodes.length = some (IteratorResult.object Id.root .undef true) := by
  simp only [nextYield,done,Series.ask]
  exact Heap.node_allocate ..
end JsProof.Test262.IteratorBuild
