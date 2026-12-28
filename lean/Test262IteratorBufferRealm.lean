import Test262IteratorBufferData

/-!
ECMA-262 (2025) §§23.2.5.1 and 23.2.5.1.4. Allocate the object
before draining the array, allocate the buffer after the iterator
finishes, then prepare its elements. The concrete prototype inherits
its values function from %TypedArray%.prototype. Its iterator result
uses the same %ArrayIteratorPrototype% as an ordinary array iterator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)
open TypedArrays (Fixed Element)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell)
open DataViews (Bytes zeros)
open IteratorIndexed (array install ordinary)

def values := initial.nodes.length
def family := values+1
def common := values+2
def instanceProto := values+3
def ctor := values+4
def bufferProto := values+5

def abstractProto : Object :=
  proto 0 [(iteratorKey,link values),(key "values",link values)]

def global (k : Element) : Object :=
  ((initial.node base.kind.globalId).getD {}).put (key k.name) (link ctor)

def realm (k : Element) : World :=
  let h := initial.setNode base.kind.globalId (global k)
  let fn := proto base.kind.functionPrototype
  let concrete := proto family [(key "prototype",.data (.object instanceProto) false false false)]
  {h with nodes := h.nodes ++ [fn,fn,abstractProto,proto common,concrete,proto 0]}

theorem inheritance (k : Element) :
    (realm k).node instanceProto = some (proto common) ∧
    (realm k).node common = some abstractProto ∧
    abstractProto.own iteratorKey = some (link values) ∧
    abstractProto.own (key "values") = some (link values) ∧
    values ≠ base.valuesId ∧ (realm k).node base.owner = some base.holder :=
  ⟨rfl,rfl,rfl,rfl,by decide,rfl⟩

def drain (k : Element) (xs : Column) : Option (ObjectId × World) := do
  guard (decide (staticRead (realm k) base.kind.globalId (key k.name) = some (.object ctor)))
  let (src,h) ← array (realm k) xs
  guard (decide (staticRead h ctor (key "prototype") = some (.object instanceProto)))
  let (i,t) := h.allocate (proto instanceProto)
  let s ← invoke t false src .symbol
  guard (inherited s.active s.id)
  let (items,w) ← Indexed.collect ordinary (xs.length+1) s.active
  guard (decide (items = xs.map Value.primitive))
  return (i,w.heap)

theorem drained {k xs i t} (ok : drain k xs = some (i,t)) :
    Get getter (realm k) base.kind.globalId (key k.name) (.object base.kind.globalId)
      (realm k).nodes.length (.normal (.object ctor),realm k) ∧
    ∃ src h u s w, array (realm k) xs = some (src,h) ∧
      Get getter h ctor (key "prototype") (.object ctor) h.nodes.length
        (.normal (.object instanceProto),h) ∧
      h.allocate (proto instanceProto) = (i,u) ∧
      invoke u false src .symbol = some s ∧
      Get getter s.active.heap s.id nextKey (.object s.id) s.active.heap.nodes.length
        (.normal (.object base.nextId),s.active.heap) ∧
      Indexed.Collected ordinary s.active (xs.map Value.primitive) w ∧ t = w.heap := by
  obtain ⟨_,constructor,rest⟩ := unpack ok
  obtain ⟨⟨src,h⟩,made,rest⟩ := unpack rest
  obtain ⟨_,parent,rest⟩ := unpack rest
  obtain ⟨s,opened,rest⟩ := unpack rest
  obtain ⟨_,found,rest⟩ := unpack rest
  obtain ⟨⟨items,w⟩,got,rest⟩ := unpack rest
  obtain ⟨_,equal,last⟩ := unpack rest
  have same := of_decide_eq_true (guarded equal)
  subst items
  cases last
  exact ⟨IteratorPlan.static_get (of_decide_eq_true (guarded constructor)) _,src,h,_,s,w,
    made,IteratorPlan.static_get (of_decide_eq_true (guarded parent)) _,rfl,opened,
    IteratorIndexed.method_found (guarded found),(Indexed.collected got).1,rfl⟩

structure Setup where
  view : Fixed
  cells : Column
  state : State

def allocated (k : Element) (xs : Column) (i : ObjectId) (h : World) : Fixed :=
  ⟨i,(h.allocate (proto bufferProto)).1,k,xs.length⟩

def prepare (p : Program) : Option Setup := do
  let (i,h) ← drain p.kind p.contents
  let a := allocated p.kind p.contents i h
  let t := (h.allocate (proto bufferProto)).2
  let cells ← convert p.kind p.contents
  guard (decide (staticRead t i iteratorKey = some (.object values)))
  let .normal _ := TypedArrays.validate (slots a) (observeSize a) (.object i) | none
  return ⟨a,cells,install t i .value⟩

theorem initialized {p s} (ok : prepare p = some s) :
    s.view.kind = p.kind ∧ s.view.count = p.contents.length ∧
    convert s.view.kind p.contents = some s.cells ∧
    TypedArrays.validate (slots s.view) (observeSize s.view)
      (.object s.view.id) = .normal s.view.record ∧
    ∃ h t, drain p.kind p.contents = some (s.view.id,h) ∧
      h.allocate (proto bufferProto) = (s.view.buffer,t) ∧
      Get getter t s.view.id iteratorKey (.object s.view.id) t.nodes.length
        (.normal (.object values),t) ∧
      s.state = install t s.view.id .value ∧
      t.node s.state.id = none ∧ s.state.active.heap.node s.state.id = some (proto base.owner) := by
  obtain ⟨⟨i,h⟩,arrayInit,rest⟩ := unpack ok
  obtain ⟨ys,madeCells,rest⟩ := unpack rest
  obtain ⟨_,seen,eq⟩ := unpack rest
  let a := allocated p.kind p.contents i h
  let t := (h.allocate (proto bufferProto)).2
  change (match TypedArrays.validate (slots a) (observeSize a) (.object a.id) with
    | .normal _ => some (Setup.mk a ys (install t i .value))
    | _ => none) = some s at eq
  rw [validated] at eq
  cases eq
  exact ⟨rfl,rfl,madeCells,validated a,h,t,arrayInit,rfl,
    IteratorPlan.static_get (of_decide_eq_true (guarded seen)) _,rfl,
    t.allocate_fresh (proto base.owner),t.node_allocate _⟩

theorem filled {p s} (ok : prepare p = some s) (little : Bool) :
    ∃ bytes, Writes s.view little 0 p.contents s.cells zeros bytes := by
  obtain ⟨_,len,ready,_⟩ := initialized ok
  exact write ready ((Nat.zero_add _).trans len.symm) little zeros
end JsProof.Test262.IteratorBuffer
