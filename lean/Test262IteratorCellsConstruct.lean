import Test262IteratorCellsMethod

/-!
An array-like copied through Object receives one numeric argument.
Construct(Object, « n ») boxes this number. The destination is an
ordinary Number wrapper. The two fresh arrays in the mapping example
are tracked separately. The species hook reads the pinned realm's
actual well-known Symbol.species.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCells
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (small equal expected instanceOf)
open IteratorCopy.Read (endObject)
open IteratorMap.Read (copy aliasName)

def arrayTarget (h : Memory) (size : Option Nat) : Option (Outcome State ObjectId) := do
  let (.normal i,t) ← ArrayFrom.arrayTarget Id.arrayProto h size | none
  return (.normal i,{t with extra:={t.extra with destinations:=i::t.extra.destinations}})

def objectTarget (h : Memory) (size : Option Nat) : Option (Outcome State ObjectId) := do
  let t ← Boxing.run wrappers h .construct ((size.map ArrayFrom.index).getD .undef)
  return (t.result,t.heap)

def construct (h : Memory) (c : V) (size : Option Nat) :=
  if c = .object Id.arrayCtor then arrayTarget h size
  else if c = .object Id.objectCtor then objectTarget h size
  else none

def ops (call : Calls State) (boxed : Bool) : ArrayFrom.Ops State where
  hooks := hooks call
  length := ArrayFrom.lengthOf (hooks call)
  construct := construct
  define := if boxed then ArrayFrom.ordinaryDefine else ArrayFrom.arrayDefine
  finish := if boxed then ArrayFrom.ordinaryLength (hooks call) else ArrayFrom.arrayLength

def species : ArraySpecies.Ops State where
  current := 0
  isArray h i := if h.extra.destinations.contains i then some (.normal true,h) else none
  get h i k :=
    let property := if k = ArraySpecies.speciesKey then speciesKey else k
    Objects.get invoke h i property (.object i) h.nodes.length
  kind _ i := if i = Id.arrayCtor then .array 0 else .other
  fresh h n := arrayTarget h (some n)
  construct h i n := construct h (.object i) (some n)

def callback (value : Datum) : ArrayCallback.Ops State where
  base := ArraySearch.ordinary invoke box fun h v =>
    match v with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none
  callable _ fn := decide (fn = .object Id.mapFn)
  invoke h fn := do
    guard (decide (fn.callback = .object Id.mapFn))
    return (.normal (.primitive value),h)
  allocate := ArraySpecies.create species
  create := ArrayFrom.arrayDefine

def request (i : ObjectId) : ArrayCallback.Request :=
  {method:=.map,receiver:=.object i,callback:=.object Id.mapFn}

def applyMap (h : Memory) (i : ObjectId) (v : Datum) : Option (ObjectId × Memory) := do
  let (.normal (.object j),t) ← ArrayCallback.invoke (callback v) h (request i) 10 | none
  return (j,t)

theorem array_created {h size i t}
    (ok : arrayTarget h size = some (.normal i,t)) :
    let obj := Arrays.build (some Id.arrayProto) (size.getD 0) []
    Arrays.Constructs (some Id.arrayProto) (ArrayFrom.args size) (some obj) ∧
    h.node i = none ∧ t.node i = some obj ∧ t.extra.destinations = i::h.extra.destinations := by
  obtain ⟨⟨out,_⟩,made,rest⟩ := unpack ok
  obtain ⟨built,eq⟩ := ArrayFrom.array_built made
  cases eq
  cases rest
  exact ⟨built,Heap.allocate_fresh ..,Heap.node_allocate ..,rfl⟩

theorem wrapped {h size out} (ok : objectTarget h size = some out) :
    ∃ t, Boxing.Executes wrappers h .construct ((size.map ArrayFrom.index).getD .undef) t ∧
      out = (t.result,t.heap) := by
  obtain ⟨_,ran,rest⟩ := unpack ok
  cases rest
  exact ⟨_,Boxing.run_iff.mp ran,rfl⟩

theorem via_species {h i n out v}
    (ok : (callback v).allocate h i n = some out) :
    ArraySpecies.Creates species h i n out := ArraySpecies.create_iff.mp ok

theorem mapped {h i v j t} (ok : applyMap h i v = some (j,t)) :
    ∃ trail, ArrayCallback.Executes (callback v) h (request i) trail ∧
      trail.result = .normal (.object j) ∧ trail.heap = t := by
  obtain ⟨⟨out,_⟩,ran,rest⟩ := unpack ok
  obtain ⟨trail,proof,_,eq⟩ := ArrayCallback.invoke_iff.mp ran
  cases out with
  | normal val =>
    cases val <;> cases rest
    exact ⟨trail,proof,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  | _ => cases rest
end JsProof.Test262.IteratorCells
