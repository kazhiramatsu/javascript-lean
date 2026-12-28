import Test262ArrayConcatCreateRead

/-!
Resolve Array.prototype.concat and the inherited Function.prototype.call.
For numeric inputs ToObject tracks the original primitive and prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatCreate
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
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open IteratorCells.Id (numberProto)

def protoKey := key "prototype"
def numberCtor := 31
def initial : Memory :=
  let h := ArrayConcatItems.initial (literal []) plain plain
  let c := ArrayAt.fn.put protoKey (.data (.object numberProto) false false false)
  {h with nodes:=h.nodes ++ [c]}

def resolved (h : Memory) :=
  checkedField h arrayCtor protoKey (.object arrayProto) &&
  checkedField h arrayProto methodKey (.object methodId)

def Resolved (h : Memory) :=
  Reads h arrayCtor protoKey (.object arrayProto) ∧ Reads h arrayProto methodKey (.object methodId)

theorem resolved_ok {h} (ok : resolved h = true) : Resolved h := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨checked_get a,checked_get b⟩

def noPrototype (h : Memory) :=
  resolved h && checkedField h methodId protoKey .undef

theorem builtin :
    Resolved initial ∧ Reads initial methodId (key "call") (.object callId) ∧
    Reads initial numberCtor protoKey (.object numberProto) ∧
    Reads initial methodId protoKey .undef :=
  ⟨resolved_ok rfl,checked_get rfl,checked_get rfl,checked_get rfl⟩

def arrayBrand (h : Memory) (i : Nat) :=
  if h.extra.wrapped.map Prod.fst = some i then some (Completion.normal false,h)
  else ArrayConcatItems.ordinary h i

def ops := ArrayConcatItems.build arrayBrand ArrayCopy.inactive

def Input.receiver : Input → V
  | .array .. => .object source
  | .number n => num n

def Input.prepare (h : Memory) : Input → Memory
  | .array n _ => h.setNode source (literal [some (.number (.ofNat n))])
  | .number _ => h
end JsProof.Test262.ArrayConcatCreate
