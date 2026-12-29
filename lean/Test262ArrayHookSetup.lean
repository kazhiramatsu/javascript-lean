import ObjectArrayDescriptor
import Test262ArrayHookRead

/-!
Install the inherited accessor using Array exotic DefineOwnProperty,
including the prototype's separate length increase. Keep the array hole
and the global counter independent.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHook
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

open ArrayBorrow (slot name)
open ArrayOrder.Read (post)
open Properties (Fields)
open IteratorMutate (increment increased)

def startLength (one : Bool) : Nat := if one then 1 else 0
def sparse (one : Bool) := Arrays.build (some arrayProto) (startLength one) []

set_option exponentiation.threshold 4096 in
theorem start :
    Arrays.Constructs (some arrayProto) [num 1] (some (sparse true)) ∧
    Arrays.literal (some arrayProto) [] = some (sparse false) :=
  ⟨Arrays.construct_iff.mp rfl,rfl⟩

set_option exponentiation.threshold 4096 in
theorem hole (one : Bool) :
    (sparse one).own (indexKey 0) = none ∧
    Arrays.lengthOf (sparse one) = some (startLength one,true) := by
  cases one <;> exact ⟨rfl,rfl⟩

def objectPrototype : Object :=
  Object.put {} (key "hasOwnProperty") (.data (.object repeated) true false true)

def Program.begin (p : Program) : Memory :=
  let vars := variableSlot (variableSlot plain (key "array") (.object source))
    (key p.counter) (num p.initial)
  let h := ((ArrayBorrow.ends.setNode source (sparse p.singleton)).setNode global vars)
    |>.setNode root objectPrototype
  (h.setNode control ArrayAt.fn).setNode repeated ArrayAt.fn

inductive Shape where
  | accessor (k : Acquire)
  | length

def Shape.fields : Shape → Fields
  | .accessor .getter => {getter:=some (some control)}
  | .accessor .setter => {setter:=some (some control)}
  | .length => {writable:=some false}

def Shape.descriptor : Shape → Object
  | .accessor .getter => plain.put Properties.Field.getter.key (.fresh (.object control))
  | .accessor .setter => plain.put Properties.Field.setter.key (.fresh (.object control))
  | .length => plain.put Properties.Field.writable.key (.fresh (flag false))

def hooks : Properties.Hooks State :=
  ⟨ArrayCopy.inactive,fun _ i => decide (i = control)⟩

def Shape.read (s : Shape) (h : Memory) : Option Memory := do
  let (i,u) := h.allocate s.descriptor
  let (.normal d,t) ← Properties.toDescriptor hooks u u.nodes.length (.object i) | none
  guard (decide (d = s.fields))
  return t

def Shape.Read (s : Shape) (h t : Memory) :=
  let (i,u) := h.allocate s.descriptor
  Properties.Converts hooks i u.nodes.length u {} Properties.order (.normal s.fields,t)

theorem read {s : Shape} {h t} (hit : s.read h = some t) : s.Read h t := by
  obtain ⟨⟨status,_⟩,ran,rest⟩ := unpack hit
  cases status with
  | normal d =>
    obtain ⟨_,test,done⟩ := unpack rest
    obtain rfl := of_decide_eq_true (guarded test)
    cases done
    exact Properties.convert_iff.mp ran
  | _ => cases rest

def Program.setup (p : Program) : Option Memory := do
  guard (checkedField p.begin arrayCtor (key "prototype") (.object arrayProto))
  let h ← (Shape.accessor p.hook).read p.begin
  let o ← h.node arrayProto
  let (n,w) ← Arrays.lengthOf o
  let a ← Arrays.element o n w (indexKey 0) (Shape.accessor p.hook).fields
  guard (decide (Arrays.lengthOf a = some (1,true)))
  return h.setNode arrayProto a

def Installed (p : Program) (g : Memory) :=
  Get IteratorCells.invoke p.begin arrayCtor (key "prototype") (.object arrayCtor)
    p.begin.nodes.length (.normal (.object arrayProto),p.begin) ∧
  ∃ h o n w a,
    (Shape.accessor p.hook).Read p.begin h ∧ h.node arrayProto = some o ∧
    Arrays.lengthOf o = some (n,w) ∧
    Arrays.Element o n w (indexKey 0) (Shape.accessor p.hook).fields a ∧
    Arrays.lengthOf a = some (1,true) ∧ g = h.setNode arrayProto a

theorem installed {p : Program} {g} (ok : p.setup = some g) : Installed p g := by
  obtain ⟨_,valid,rest⟩ := unpack ok
  obtain ⟨h,desc,rest⟩ := unpack rest
  obtain ⟨o,found,rest⟩ := unpack rest
  obtain ⟨⟨n,w⟩,size,rest⟩ := unpack rest
  obtain ⟨a,changed,rest⟩ := unpack rest
  obtain ⟨_,test,done⟩ := unpack rest
  cases done
  exact ⟨checked_get (guarded valid),h,o,n,w,a,read desc,found,size,Arrays.element_iff.mp changed,
    of_decide_eq_true (guarded test),rfl⟩
end JsProof.Test262.ArrayHook
