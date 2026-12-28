import Test262IteratorStreamSequences

/-!
Generators and array iterators hold distinct positions, keyed by
receiver identity. A dense array in this fragment is immutable over
the lifetime of its iterator. The iterator can therefore keep its
ordered remaining primitive values. Array.from and compareArray retain
arbitrary object identities in their results.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorStream
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Binding staticRead hidden iterProto)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration.Helper (Request)
open IteratorTrace (Cell Memory Response data save stuck root arrayProto helperProto)
open Iteration (Record)

open IteratorTrace (sequence localValue)

def globalId := IteratorTrace.initial.nodes.length
def identityFn := globalId+1
def advanceFn := globalId+2
def closeFn := globalId+3
def arrayNext := globalId+4
def finiteProto := globalId+5
def loopProto := globalId+6
def listProto := globalId+7
def iteratorKey : Key := .symbol Symbols.Constant.iterator.id

def generatorProto : Object :=
  {prototype := some iterProto,properties := [(nextKey,hidden advanceFn),(returnKey,hidden closeFn)]}

def arrayIterator : Object :=
  {prototype := some iterProto,properties := [(nextKey,hidden arrayNext)]}

def initial : Memory :=
  let h := IteratorTrace.initial.setNode iterProto
    (IteratorPlan.builtin.put iteratorKey (hidden identityFn))
  {h with nodes := h.nodes ++ [{},{},{},{},{},generatorProto,generatorProto,arrayIterator]}

structure Env where
  strict : Bool
  generator : Option Source := none
  callbacks : List (ObjectId × Callback) := []

structure State where
  env : Env
  heap : Memory

def create (h : Memory) (p : ObjectId) (xs : List Datum) : V × Memory :=
  let (i,t) := h.allocate {prototype := some p}
  (.object i,sequence t i xs)

theorem created {h p xs v t} (ok : create h p xs = (v,t)) :
    ∃ i, v = .object i ∧ h.node i = none ∧ t.node i = some {prototype := some p} ∧
      (data t).sequences.lookup i = some xs := by
  cases ok
  refine ⟨(h.allocate {prototype := some p}).1,rfl,h.allocate_fresh _,h.node_allocate _,?_⟩
  change ((h.nodes.length,xs)::(data h).sequences).lookup h.nodes.length = some xs
  have same : (h.nodes.length == h.nodes.length) = true := Nat.beq_refl _
  rw [List.lookup_cons,same]

def instantiate (h : Memory) (code : Source) : Option (V × Memory) := do
  let (xs,forever) ← transient code
  return create h (if forever then loopProto else finiteProto) xs

def resume (h : Memory) (i : ObjectId) (isArray : Bool) (q : Request) : Response := Id.run do
  let some o := h.node i | return stuck h
  let some xs := (data h).sequences.lookup i | return stuck h
  if isArray then
    if o.prototype = some listProto ∧ q = .next then return series h i q xs
  else
    if o.prototype = some finiteProto then return series h i q xs
    if o.prototype = some loopProto then return running h i q xs
  return stuck h

theorem finite {h : Memory} {i xs o} (node : h.node i = some o)
    (brand : o.prototype = some finiteProto) (rest : (data h).sequences.lookup i = some xs)
    (q : Request) : resume h i false q = series h i q xs := by
  unfold resume
  rw [node]
  dsimp only [Id.run]
  rw [rest]
  dsimp only
  rw [brand]
  rfl

theorem finite_return {h : Memory} {i xs o} (node : h.node i = some o)
    (brand : o.prototype = some finiteProto) (rest : (data h).sequences.lookup i = some xs) :
    (data (resume h i false .leave).2).sequences.lookup i = some [] := by
  rw [finite node brand rest]
  exact (requested h i .leave xs).1

def readItems (h : Memory) (i : ObjectId) : Nat → Nat → Option (List V)
  | _,0 => some []
  | j,n+1 => do
    let v ← staticRead h i (Assign.indexKey j)
    return v :: (← readItems h i (j+1) n)

def readArray (h : Memory) (i : ObjectId) : Option (List V) := do
  let o ← h.node i
  guard (decide (o.prototype = some arrayProto))
  let .primitive (.number size) ← staticRead h i Assign.lengthKey | none
  let .natural n := ArraySearch.truncate size | none
  guard (decide (n ≤ 40) && size.strictEqual (.ofNat n))
  readItems h i 0 n

def primitive : V → Option Datum
  | .primitive d => some d
  | _ => none

def arrayValues (h : Memory) (i : ObjectId) : Option Response := do
  let xs ← readArray h i
  let ds ← xs.mapM primitive
  let (v,t) := create h listProto ds
  return (.normal v,t)

def originalThis (mode : Bool) : V := if mode then .undef else .object globalId

theorem this_bound (h : Memory) (box : Assign.Boxing Cell) (mode : Bool) :
    ArrayCallback.BindsThis box globalId h mode .undef (originalThis mode) h := by
  cases mode with
  | false => exact .undef
  | true => exact .exactValue
end JsProof.Test262.IteratorStream
