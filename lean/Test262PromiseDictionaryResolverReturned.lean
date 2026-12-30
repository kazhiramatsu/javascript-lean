import Test262PromiseDictionaryResolverRead
import Test262PromiseCallableCapture
import Test262PromiseDictionaryLedger

/-!
The replacement static method ignores its argument and returns one of the saved thenables. Invoke must use that identity and method. Both methods update a distinct counter and return without invoking either closure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryResolver
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Returned
open PromiseDictionary (Variant)
open GeneratorMeta (fn functionProto World)
open PromiseCallable (subscribe create)
def thenable (f : ObjectId) : Object :=
  {prototype:=some 0,properties:=[(key "then",.fresh (.object f))]}

def input : Object := {prototype:=some 0,properties:=[(key "key",.fresh (.object 11))]}

def initial : World :=
  let h : World := {helpers:=.plain}
  let (_,h) := h.fresh .plain (thenable 13)
  let (_,h) := h.fresh .plain (thenable 14)
  let (_,h) := h.fresh .ordinary (fn functionProto "then" 0)
  let (_,h) := h.fresh .ordinary (fn functionProto "then" 0)
  let (_,h) := h.fresh .ordinary ((fn functionProto "Constructor" 1).put (key "resolve") (.fresh (.object 16)))
  let (_,h) := h.fresh .ordinary (fn functionProto "" 0)
  let (_,h) := h.fresh .plain input
  let (_,h) := h.fresh .ordinary (fn functionProto "" 0)
  let (_,h) := h.fresh .ordinary (fn functionProto "" 0)
  (create h .executor).2

abbrev Trace := List (ObjectId × V × List V)

def run (op : Variant) (replacement : Bool) : Option Trace := do
  let h := initial
  guard ((h.role 15).constructible && (h.role 20).callable &&
    (h.role 18).callable && (h.role 19).callable)
  let .object resolve ← h.data 15 (key "resolve") | none
  guard (resolve = 16)
  let o ← h.heap.node 17
  let [k] := o.ownKeys | none
  guard ((o.own k).any Descriptor.enumerable)
  let value ← h.data 17 k
  let id := if replacement then 12 else 11
  let sub := subscribe h 0 (match op with | .all => .all | .settled => .settled false)
  let some a := sub.arguments.fulfilled | none
  let b := (sub.arguments.rejected.map PromiseCallable.Element.id).getD 19
  let .object f ← sub.world.data id (key "then") | none
  guard (f = 13 ∨ f = 14)
  return [(resolve,.object 15,[value]),(f,.object id,[.object a.id,.object b])]

def order (v : Variant) (replacement : Bool) : Trace :=
  [(16,.object 15,[.object 11]),(if replacement then 14 else 13,
    .object (if replacement then 12 else 11),[.object 21,
     .object (match v with | .all => 19 | .settled => 22)])]

theorem invoked (v : Variant) (replacement : Bool) :
    run v replacement = some (order v replacement) := by cases v <;> cases replacement <;> rfl

theorem no_callback (v : Variant) :
    let h := PromiseDictionaryLedger.begin initial.heap
    ∃ t, PromiseDictionaryLedger.Played v h [.add (key "key"),.close] [.silent,.silent] t ∧
      t.remaining = 1 ∧ t.scanning = false := by
  let h := PromiseDictionaryLedger.begin initial.heap
  exact ⟨(h.add (key "key")).close,PromiseDictionaryLedger.played_iff.mp rfl,rfl,rfl⟩
end Returned
end JsProof.Test262.PromiseDictionaryResolver
