import Test262ArrayFlatRead

/-!
A shared heap keeps distinct object identities across statements and assertions.
Own global data slots retain attributes on assignment. Argument objects expose
length and indexed values with no mapped formal parameters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)

def fn (mapped : Bool) := if mapped then ArrayCopy.numberId else methodId
def textOf (mapped : Bool) := if mapped then "flatMap" else "flat"

def parent : Object :=
  let p := IteratorCells.arrayPrototype.put (key "flat") (.data (.object methodId) true false true)
  p.put (key "flatMap") (.data (.object (fn true)) true false true)

def valueFn := 5
def textFn := 6
def bindFn := 7

def inherited :=
  let p := ({} : Object).put Conversion.valueOfKey (.data (.object valueFn) true false true)
  p.put Conversion.toStringKey (.data (.object textFn) true false true)

def functionParent :=
  let p := plain.put (key "call") (.data (.object callId) true false true)
  p.put (key "bind") (.data (.object bindFn) true false true)

def initial : Memory :=
  let h := (ArrayBorrow.blank.setNode arrayProto parent).setNode root inherited
  (h.setNode functionProto functionParent).setNode bindFn ArrayAt.fn

def readVar (h : Memory) (name : String) : Option V := do
  let holder ← h.node global
  guard (holder.own (key name)).isSome
  Indexed.read h global (key name)

def writeVar (h : Memory) (fresh : Bool) (name : String) (v : V) : Option Memory := do
  let o ← h.node global
  let k := key name
  guard (decide ((o.own k).isNone = fresh))
  let t := if fresh then h.setNode global (variableSlot o k .undef) else h
  setValue t global k v

def IsWrite (h : Memory) (fresh : Bool) (name : String) (v : V) (z : Memory) :=
  ∃ o, h.node global = some o ∧ (o.own (key name)).isNone = fresh ∧
    let t := if fresh then h.setNode global (variableSlot o (key name) .undef) else h
    Objects.Set IteratorCells.invoke t global (key name) v (.object global)
      t.nodes.length (.normal true,z)

theorem written {h fresh name v z} (ok : writeVar h fresh name v = some z) :
    IsWrite h fresh name v z := by
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,check,ok⟩ := unpack ok
  exact ⟨o,node,of_decide_eq_true (guarded check),assigned ok⟩

theorem read {h x v} (hit : readVar h x = some v) :
    Get IteratorCells.invoke h global (key x) (.object global) h.nodes.length (.normal v,h) := by
  obtain ⟨_,_,hit⟩ := unpack hit
  obtain ⟨_,_,hit⟩ := unpack hit
  exact Indexed.get_data hit _

def argumentsObject (xs : List V) : Object :=
  let o := Arrays.build (some root) xs.length (xs.map some)
  o.put lengthKey (.data (num xs.length) true false true)

theorem actual_length (xs : List V) :
    (argumentsObject xs).own lengthKey = some (.data (num xs.length) true false true) :=
  Object.own_put _ _ _

theorem actual_slot (xs : List V) (small : xs.length ≤ Arrays.maxLength)
    {i} (idx : i < Arrays.maxLength) :
    (argumentsObject xs).own (indexKey i) =
      (Arrays.slot (xs.map some) i).map Descriptor.fresh := by
  rw [argumentsObject,Object.own_put_other _ (Arrays.indexKey_not_length idx)]
  exact Arrays.build_slot _ _ (by rw [List.length_map];exact small) idx

def record (h : Memory) (o : Object) : V × Memory :=
  let (i,t) := h.allocate o
  (.object i,t)

def build (h : Memory) (xs : List V) : Option (V × Memory) := do
  let o ← Arrays.literal (some arrayProto) (xs.map some)
  let (i,t) := h.allocate o
  return (.object i,{t with extra:={t.extra with destinations:=i::t.extra.destinations}})

theorem built {h xs v t} (ok : build h xs = some (v,t)) :
    ∃ i o, v = .object i ∧ h.node i = none ∧ t.node i = some o ∧
      i ∈ t.extra.destinations ∧ o.prototype = some arrayProto ∧
      Arrays.lengthOf o = some (xs.length,true) ∧
      ∀ j, j < Arrays.maxLength →
        o.own (indexKey j) = (Arrays.slot (xs.map some) j).map Descriptor.fresh := by
  obtain ⟨o,lit,ok⟩ := unpack ok
  cases ok
  have info := Arrays.literal_length lit
  rw [List.length_map] at info
  exact ⟨_,o,rfl,h.allocate_fresh o,h.node_allocate o,.head _,info.2,info.1,
    Arrays.literal_slot lit⟩

def single (result : V × Memory) := ([result.1],result.2)

def Term.values (alias : Bool) (h : Memory) : Term → Option (List V × Memory)
  | .nil => some ([],h)
  | .pair a b => do
    let ([x],t) ← a.values alias h | none
    let (xs,u) ← b.values alias t
    return (x::xs,u)
  | .variable x => do return ([← readVar h x],h)
  | .datum v => some ([.primitive v],h)
  | .emptyObject parent => some (single (record h (if parent then plain else {})))
  | .noop => some (single (record h ArrayAt.fn))
  | .symbol =>
    let (i,t) := h.allocate plain
    some ([.symbol (100+i)],t)
  | .array items => do
    let (xs,t) ← items.values alias h
    return single (← build t xs)
  | .actuals xs => do
    guard alias
    let (vs,t) ← xs.values alias h
    guard (decide (vs.length ≤ Arrays.maxLength))
    return single (record t (argumentsObject vs))
  | .like length first => do
    let ([len],t) ← length.values alias h | none
    let ([v],u) ← first.values alias t | none
    let o := (plain.put lengthKey (.fresh len)).put (indexKey 0) (.fresh v)
    return single (record u o)

def Term.one (alias : Bool) (h : Memory) (x : Term) : Option (V × Memory) := do
  let ([v],t) ← x.values alias h | none
  return (v,t)
end JsProof.Test262.ArrayFlat
