import Test262ArraySortHooksRead

/-!
Object.defineProperty converts a real descriptor object before
installing a nonenumerable, nonconfigurable accessor pair. The empty
log already exists at that point. Array literal creation uses own
definitions, so defining or eliding an index does not invoke a setter.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortHooks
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)

def descriptorId := global
def getter := ArrayCopy.numberId
def setter := ArrayCopy.speciesId
def ownId := ArrayCopy.userProto
def defineId := ArrayCopy.testProto
def desc : Object :=
  let d := plain.put Properties.Field.getter.key (.fresh (.object getter))
  d.put Properties.Field.setter.key (.fresh (.object setter))

def fields : Properties.Fields := {getter:=some (some getter),setter:=some (some setter)}
def hooks : Properties.Hooks State :=
  ⟨ArrayCopy.inactive,fun _ i => decide (i = getter ∨ i = setter)⟩

def rootObject : Object := Object.put {} (key "hasOwnProperty") (.data (.object ownId) true false true)
def constructor : Object :=
  let c := ArrayAt.fn.put (key "prototype") (.data (.object root) false false false)
  c.put (key "defineProperty") (.data (.object defineId) true false true)
def arrayMethods : Object :=
  let o := IteratorCells.arrayPrototype.put (key "sort") (.data (.object methodId) true false true)
  o.put (key "push") (.data (.object pushId) true false true)

def initial : Memory :=
  let h := ArrayCopy.initial .sorted plain (literal []) desc
  let h := (h.setNode objectCtor constructor).setNode root rootObject
  let h := (h.setNode ownId ArrayAt.fn).setNode defineId ArrayAt.fn
  h.setNode arrayProto arrayMethods

def Reads (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  Get IteratorCells.invoke h i k (.object i) h.nodes.length (.normal v,h)

def Program.property (p : Program) := Key.string p.name

theorem prepared :
    Reads initial objectCtor (key "defineProperty") (.object defineId) ∧
    Reads initial objectCtor (key "prototype") (.object root) ∧
    initial.node control = some (literal []) ∧
    Properties.Converts hooks descriptorId initial.nodes.length initial {}
      Properties.order (.normal fields,initial) :=
  ⟨checked_get rfl,checked_get rfl,rfl,Properties.convert_iff.mp rfl⟩

def Program.start (p : Program) : Option Memory := do
  guard p.property.arrayIndex.isSome
  let (.normal v,t) ← Properties.applyOne .object initial root p.property fields | none
  guard (decide (v = .object root))
  let o ← Arrays.literal (some arrayProto) (p.items.map (Option.map Value.primitive))
  return t.setNode source o

def Program.Defined (p : Program) (t : Memory) :=
  Properties.defineProperty .object hooks initial initial.nodes.length (.object root)
    p.property (.object descriptorId) = some (.normal (.object root),t)

def Program.Start (p : Program) (h : Memory) : Prop :=
  p.property.arrayIndex.isSome = true ∧ ∃ t o, p.Defined t ∧
    Properties.Applies .object initial root p.property fields (.normal (.object root),t) ∧
    Arrays.literal (some arrayProto) (p.items.map (Option.map Value.primitive)) = some o ∧
    h = t.setNode source o

theorem started {p : Program} {h} (ok : p.start = some h) : p.Start h := by
  obtain ⟨_,idx,ok⟩ := unpack ok
  obtain ⟨⟨c,t⟩,made,ok⟩ := unpack ok
  cases c with
  | normal v =>
    obtain ⟨_,valid,rest⟩ := unpack ok
    obtain ⟨o,created,finish⟩ := unpack rest
    cases finish
    obtain rfl := of_decide_eq_true (guarded valid)
    refine ⟨guarded idx,t,o,?_,Properties.applyOne_iff.mp made,created,rfl⟩
    unfold Program.Defined
    have read : Properties.toDescriptor hooks initial initial.nodes.length (.object descriptorId) =
        some (.normal fields,initial) := Properties.convert_iff.mpr prepared.2.2.2
    rw [Properties.after_conversion read]
    exact made
  | _ => cases ok
end JsProof.Test262.ArraySortHooks
