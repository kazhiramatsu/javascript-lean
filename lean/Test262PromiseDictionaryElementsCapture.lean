import Test262PromiseDictionaryElementsRead
import Test262PromiseCallableInspect
import Test262PromiseDictionaryLedger

/-!
Capture the two sets of handler references through the actual selected then methods. Neither thenable invokes a callback. The outer caller supplies two callable arguments to the executor and its static resolver returns the input object unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryElements
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
open GeneratorMeta (World fn functionProto)
open PromiseCallable (subscribe create Resident)

def method (id : ObjectId) : Object :=
  {prototype:=some 0,properties:=[(key "then",.fresh (.object id))]}

def input : Object :=
  {prototype:=some 0,properties:=[(key "first",.fresh (.object 11)),(key "second",.fresh (.object 12))]}

def initial (op : Variant) : World :=
  let both := decide (op = .settled)
  let h : World := {helpers:=.property}
  let (_,h) := h.fresh .plain (method 13)
  let (_,h) := h.fresh .plain (method 14)
  let (_,h) := h.fresh .ordinary (fn functionProto "then" (if both then 2 else 1))
  let (_,h) := h.fresh .ordinary (fn functionProto "then" (if both then 2 else 1))
  let (_,h) := h.fresh .ordinary ((fn functionProto "Constructor" 1).put (key "resolve") (.fresh (.object 16)))
  let (_,h) := h.fresh .ordinary (fn functionProto "" 1)
  let (_,h) := h.fresh .plain input
  let (_,h) := h.fresh .ordinary (fn functionProto "thrower" 1)
  let (_,h) := create h .executor
  (h.fresh .ordinary (fn functionProto "" 0)).2

def group : Variant → PromiseCallable.Group
  | .all => .all
  | .settled => .settled false

def capture (op : Variant) (resolver : ObjectId) (h : World) (k : Key)
    (row : Nat) : Option World := do
  let o ← h.heap.node 17
  let some d := o.own k | none
  guard d.enumerable
  let .object v ← h.data 17 k | none
  guard (resolver = 16)
  let sub := subscribe h row (group op)
  let .object addr ← sub.world.data v (key "then") | none
  let label ← match addr with
    | 13 => some "first"
    | 14 => some "second"
    | _ => none
  let some yes := sub.arguments.fulfilled | none
  guard (yes.index = row)
  let h ← sub.world.bind (label ++ "OnFulfilled") (.object yes.id)
  match op with
  | .all =>
    guard sub.arguments.rejected.isNone
    return h
  | .settled =>
    let some no := sub.arguments.rejected | none
    guard (no.index = row ∧ no.cell = yes.cell ∧ no.id ≠ yes.id)
    h.bind (label ++ "OnRejected") (.object no.id)

def invoke (op : Variant) : Option World := do
  let h := initial op
  guard ((h.role 15).constructible && (h.role 19).callable &&
    (h.role 20).callable && (h.role 18).callable)
  let .object resolver ← h.data 15 (key "resolve") | none
  let [a,b] := (← h.heap.node 17).ownKeys | none
  let h ← capture op resolver h a 0
  capture op resolver h b 1

open PromiseDictionaryLedger (begin step run)
def inputs : List PromiseDictionaryLedger.Event := [.add (key "first"),.add (key "second"),.close]

theorem awaiting (op : Variant) :
    ∃ t, PromiseDictionaryLedger.Played op (begin (initial op).heap) inputs
      [.silent,.silent,.silent] t ∧ t.scanning = false ∧ t.remaining = 2 ∧
      t.keys = input.ownKeys := by
  let s := begin (initial op).heap
  let t := ((s.add (key "first")).add (key "second")).close
  exact ⟨t,PromiseDictionaryLedger.played_iff.mp rfl,rfl,rfl,rfl⟩

theorem resident_all {t : World} (performed : invoke .all = some t) :
    t.read "firstOnFulfilled" = some (.object 21) ∧
    t.read "secondOnFulfilled" = some (.object 22) ∧
    Resident t 21 (.element .all) ∧ Resident t 22 (.element .all) := by
  cases performed
  exact ⟨rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem resident_settled {t : World} (performed : invoke .settled = some t) :
    t.read "firstOnFulfilled" = some (.object 21) ∧
    t.read "firstOnRejected" = some (.object 22) ∧
    t.read "secondOnFulfilled" = some (.object 23) ∧
    t.read "secondOnRejected" = some (.object 24) ∧
    Resident t 21 (.element (.settled false)) ∧ Resident t 22 (.element (.settled true)) ∧
    Resident t 23 (.element (.settled false)) ∧ Resident t 24 (.element (.settled true)) := by
  cases performed
  exact ⟨rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
end JsProof.Test262.PromiseDictionaryElements
