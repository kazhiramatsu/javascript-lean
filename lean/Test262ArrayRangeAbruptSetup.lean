import Test262ArrayRangeAbruptRead

/-!
Set up method and function identities, a plain target, a single handler
and ordinary property descriptors. The target remains distinct from the
proxy used as receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRangeAbrupt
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

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open Properties (Fields)
open ArrayThis.Read (eq3)
open ArrayEdge.Read (throwing)
open Proxies

def proxyId := control
def handler := expected
def trapId := repeated
def fillId := ArrayCopy.numberId
def reverseId := ArrayCopy.speciesId
def unshiftId := ArrayEdge.pushId
def introArray := global

def arrayPrototype :=
  let a := IteratorCells.arrayPrototype
  let a := a.put (key "copyWithin") (.data (.object methodId) true false true)
  let a := a.put (key "fill") (.data (.object fillId) true false true)
  let a := a.put (key "reverse") (.data (.object reverseId) true false true)
  a.put (key "unshift") (.data (.object unshiftId) true false true)

def initial := (ArrayBorrow.blank.setNode arrayProto arrayPrototype).setNode trapId ArrayAt.fn

def Trap.key : Trap → Key
  | .has => GeneratorMeta.key "has"
  | .remove .. => GeneratorMeta.key "deleteProperty"

def Descriptor.fields : Descriptor → Fields
  | .fixed => {configurable:=some false,writable:=some true}
  | .setter => {setter:=some (some trapId)}

def Descriptor.attributes : Descriptor → Object
  | .fixed =>
    let o := plain.put Properties.Field.configurable.key (.fresh (flag false))
    o.put Properties.Field.writable.key (.fresh (flag true))
  | .setter => plain.put Properties.Field.setter.key (.fresh (.object trapId))

def descriptorHooks : Properties.Hooks State :=
  ⟨ArrayCopy.inactive,fun _ f => decide (f = trapId)⟩

def Receiver.target (r : Receiver) : Object :=
  let o := match r.field with
    | some (k,v) => plain.put (.string k) (.fresh (.primitive v))
    | none => plain
  o.put lengthKey (.fresh (num r.size))

def Receiver.id (r : Receiver) := match r.effect with
  | .trap .. => proxyId
  | .define .. => source

def install (h : Memory) : Effect → Option Memory
  | .trap trap => some (h.setNode handler (plain.put trap.key (.fresh (.object trapId))))
  | .define k d => do
    let (id,u) := h.allocate d.attributes
    let (.normal fields,t) ← Properties.toDescriptor descriptorHooks u u.nodes.length
      (.object id) | none
    guard (decide (fields = d.fields))
    let o ← t.node source
    let z ← Properties.define o (.string k) fields
    return t.setNode source z

def Installed (h : Memory) (effect : Effect) (g : Memory) :=
  match effect with
  | .trap trap => g = h.setNode handler (plain.put trap.key (.fresh (.object trapId)))
  | .define k d =>
    let (id,u) := h.allocate d.attributes
    ∃ t o z, Properties.Converts descriptorHooks id u.nodes.length u {} Properties.order
      (.normal d.fields,t) ∧ t.node source = some o ∧
      Properties.Applied o (.string k) d.fields z ∧ g = t.setNode source z

theorem installed {h effect g} (ok : install h effect = some g) : Installed h effect g := by
  cases effect with
  | trap => cases ok;rfl
  | define =>
    obtain ⟨⟨status,_⟩,read,rest⟩ := unpack ok
    cases status with
    | normal d =>
      obtain ⟨_,valid,rest⟩ := unpack rest
      obtain rfl := of_decide_eq_true (guarded valid)
      obtain ⟨o,found,rest⟩ := unpack rest
      obtain ⟨z,applied,done⟩ := unpack rest
      cases done
      exact ⟨_,o,z,Properties.convert_iff.mp read,found,Properties.define_iff.mp applied,rfl⟩
    | _ => cases rest

theorem prepared :
    ArrayEdge.resolved initial "copyWithin" methodId = true ∧
    ArrayEdge.resolved initial "fill" fillId = true ∧
    ArrayEdge.resolved initial "unshift" unshiftId = true := ⟨rfl,rfl,rfl⟩
end JsProof.Test262.ArrayRangeAbrupt
