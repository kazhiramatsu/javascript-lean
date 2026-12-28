import Test262IteratorMapRead
import ObjectIteratorIndexedData

/-!
Each iterator invocation allocates its result object and uses the
same private method code. The method identity is unobservable.
The two result bindings are shifted by next(), including the final
done result. A second invocation reuses the items object and resets
only the two result aliases.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)


namespace Id
def root := 0
def global := 1
def arrayProto := 2
def first := 3
def second := 4
def third := 5
def firstResult := 6
def secondResult := 7
def thirdResult := 8
def firstReturn := 9
def secondReturn := 10
def log := 11
def explicit := 12
def source := 13
def opener := 14
def advance := 15
def mapper := 16
def arrayCtor := 17
end Id

structure State where
  current : ObjectId := Id.firstResult
  next : ObjectId := Id.secondResult
  active : Option ObjectId := none
  value : V := .object Id.firstReturn
  later : V := .object Id.secondReturn
  unsupported : Bool := false

abbrev Memory := Heap State

def object : Object := {prototype := some Id.root}

def emptyArray := Arrays.build (some Id.arrayProto) 0 []

def source : Body → Object
  | .list xs .. =>
    {object with properties :=
      (lengthKey,.fresh (ArrayFrom.index xs.length)) :: Arrays.cells 0 (xs.map fun x => some (.primitive (.number x)))}
  | _ => object.put iteratorKey (.fresh (.object Id.opener))

def item (done : Bool) := object.put doneKey (.fresh (flag done))

def delivered (done : Bool) (i : ObjectId) :=
  (item done).put valueKey (.fresh (.object i))

def initial (body : Body) : Memory :=
  let array := Arrays.build (some Id.root) 0 []
  let (terminal,state) := match body with
    | .lengths => (item true, ({current:=Id.thirdResult,next:=Id.thirdResult} : State))
    | _ => (delivered true Id.third,{})
  ⟨[{},object,array,object,object,object,delivered false Id.first,delivered false Id.second,
    terminal,object,object,emptyArray,object,source body,object,object,object,object],state⟩

def reset (h : Memory) : Memory :=
  let (i,t) := h.allocate (item false)
  let (j,u) := t.allocate (item true)
  {u with extra:={u.extra with current:=i,next:=j}}

def openIterator (h : Memory) : Outcome State V :=
  let (i,t) := h.allocate (object.put nextKey (.fresh (.object Id.advance)))
  (.normal (.object i),{t with extra:={t.extra with active:=some i}})

def afterNext (body : Body) (h : Memory) : ObjectId × Memory :=
  match body with
  | .pair => (Id.thirdResult,h)
  | .lengths => (h.extra.next,h)
  | _ => h.allocate (item true)

def advance (body : Body) (h : Memory) : Outcome State V :=
  let (j,t) := afterNext body h
  (.normal (.object h.extra.current),
    {t with extra:={t.extra with current:=h.extra.next,next:=j}})

def Body.mapper : Body → V
  | .lengths | .pair => .undef
  | _ => .object Id.mapper

def Body.self : Body → V
  | .receiver .explicit | .list _ _ true => .object Id.explicit
  | _ => .undef

def Body.context (body : Body) : ArrayFrom.Context where
  constructor := .object Id.arrayCtor
  items := .object Id.source
  mapper := body.mapper
  thisArg := body.self
  symbol := Symbols.Constant.iterator.id

theorem origin (body : Body) :
    (initial body).node Id.source = some (source body) ∧
    (initial body).node Id.log = some emptyArray ∧
    (initial body).node Id.firstResult = some (delivered false Id.first) ∧
    (initial body).node Id.secondResult = some (delivered false Id.second) := by
  cases body <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem shifted (body : Body) (h : Memory) :
    (advance body h).1 = .normal (.object h.extra.current) ∧
    (advance body h).2.extra.current = h.extra.next ∧
    (advance body h).2.extra.next = (afterNext body h).1 := ⟨rfl,rfl,rfl⟩

theorem new_iterator (h : Memory) :
    let i := h.nodes.length
    let t := (openIterator h).2
    (openIterator h).1 = .normal (.object i) ∧ t.extra.active = some i ∧
    t.node i = some (object.put nextKey (.fresh (.object Id.advance))) :=
  ⟨rfl,rfl,Heap.node_allocate ..⟩
end JsProof.Test262.IteratorMap
