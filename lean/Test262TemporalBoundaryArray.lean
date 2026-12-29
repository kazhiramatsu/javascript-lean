import Test262TemporalBoundaryCycle
import Test262TemporalChainTable
import Test262TemporalMonthIterator

/-!
Array literals are allocated on the same growing heap as the date
and duration objects. The two for-of loops call the inherited values
method and read next once on each new iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)
open TopLevel (Env)
open TemporalChain (Vars Write)

namespace Dense
open IntrinsicOwn (HasSlot)
open Iteration
open TemporalMonth (data_read running)

structure Methods (r : Host) (w : World S) : Prop where
  iterator : HasSlot w.heap r.arrayProto (.symbol 2) (.data (.object r.valuesId) true false true)
  step : ValueSlot w.heap r.iterProto "next" r.nextId
  callable : r.calls r.valuesId = true ∧ r.calls r.nextId = true

structure Table (r : Host) (w : World S) (i : ObjectId) (xs : List V) : Prop where
  node : TemporalChain.ArrayAt r.host w i xs
  fits : xs.length ≤ Arrays.maxLength

def Build (r : Host) (w : World S) (xs : List V) (i : ObjectId) (t : World S) :=
  Enumerate.create (TemporalChain.factory r.host) w.heap xs = some (i,t.heap) ∧
  Table r t i xs ∧ w.extendsHeap t

structure Opened (r : Host) (w : World S) (i : ObjectId) (t : World S) : Prop where
  callable : r.calls r.valuesId = true ∧ r.calls r.nextId = true
  lookup : ∀ call, Get call w.heap i (.symbol 2) (.object i) 2 (.normal (.object r.valuesId),w.heap)
  iterator : t = w.push {prototype := some r.iterProto} none
  method : ∀ call, Get call t.heap w.heap.nodes.length (key "next") (.object w.heap.nodes.length)
    2 (.normal (.object r.nextId),t.heap)
  kept : w.extendsHeap t

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}
variable {xs : List V}

theorem exampleMethods (p : Params) : Methods Example.realm (Example.world p) :=
  ⟨⟨Example.arrayProto,rfl,Object.own_put ..⟩,
    ⟨TemporalInvalid.Example.box _ _,rfl,Object.own_put ..⟩,rfl,rfl⟩

theorem Methods.keep (h : Methods r w) (ex : w.extendsHeap t) : Methods r t := by
  exact ⟨TemporalBrand.keeps ex h.iterator,TemporalBrand.keeps ex h.step,h.callable⟩

theorem Table.keep (h : Table r w i xs) (ex : w.extendsHeap t) :
    Table r t i xs := ⟨h.node.keep ex,h.fits⟩

theorem build (r : Host) (w : World S) (ok : xs.length ≤ Arrays.maxLength) :
    ∃ i t, Build r w xs i t := by
  let o := TemporalChain.dense r.host xs
  refine ⟨w.heap.nodes.length,w.push o none,?_,⟨w.heap.node_allocate o,ok⟩,w.push_preserves _ _⟩
  have small : (xs.map some).length ≤ Arrays.maxLength := by rw [List.length_map];exact ok
  rw [Enumerate.create,Arrays.literal,ite_eq_left small,List.length_map]
  rfl

theorem opened (m : Methods r w) (h : Table r w i xs) : ∃ t, Opened r w i t := by
  obtain ⟨⟨o,parent,slot⟩,⟨obj,node,own⟩,calls⟩ := m
  let iter : Object := {prototype := some r.iterProto}
  have ex := w.push_preserves iter none
  refine ⟨w.push iter none,calls,?_,rfl,?_,ex⟩
  · intro call
    exact ArrayCallback.Dense.inherited call (k := .symbol 2) rfl (by intro;contradiction)
      h.fits h.node parent slot
  · intro call
    exact ⟨_,.parent (w.heap.node_allocate iter) rfl rfl (.own (ex.2 _ _ node).1 own),.data⟩

theorem Table.limit (h : Table r w i xs) : xs.length ≤ ArraySearch.limit :=
  Nat.le_trans h.fits (by decide)

theorem measured (h : Table r w i xs) : Indexed.size w.heap i = some xs.length := by
  have len := data_read (w:=w) (i:=i) (o:=TemporalChain.dense r.host xs) h.node
    (d:=Assign.lengthKey) (v:=CountedLoop.value xs.length) (a:=true) (b:=false) (c:=false) rfl
  rw [Indexed.size,len]
  exact congrArg some (ArraySearch.length_nat h.limit)

end Dense

end JsProof.Test262.TemporalBoundary
