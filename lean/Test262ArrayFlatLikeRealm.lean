import Test262ArrayFlatLikeRead

/-!
Resolve [].flatMap.call before entering the built-in. Both the ordinary
iterator and the gap schedule use the same array constructor policy.
The non-array path skips the constructor field entirely.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatLike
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
open ArrayFlat (Term Reads Reply)
open ArrayFlatSpecies.Read (arrayTerm)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment)

def mapper := expected
def poison := repeated
def sizeGetter := IteratorCells.Id.mapFn

def initial :=
  let h := ArrayFlat.initial.setNode mapper ArrayAt.fn
  (h.setNode poison ArrayAt.fn).setNode sizeGetter ArrayAt.fn

def request (id : ObjectId) : Objects.ArrayFlat.Request :=
  ⟨.flatMap (.object mapper) .undef,.object id⟩

def enter (h : Memory) : Option Memory := do
  let (.object i,t) ← ArrayFlat.build h [] | none
  guard (checkedField t i (key "flatMap") (.object (ArrayFlat.fn true)))
  guard (checkedField t (ArrayFlat.fn true) (key "call") (.object callId))
  return t

def Entered (h t : Memory) :=
  ∃ i, ArrayFlat.build h [] = some (.object i,t) ∧
    Reads t i (key "flatMap") (.object (ArrayFlat.fn true)) ∧
    Reads t (ArrayFlat.fn true) (key "call") (.object callId)

theorem entered {h t} (ok : enter h = some t) : Entered h t := by
  obtain ⟨⟨v,_⟩,made,ok⟩ := unpack ok
  cases v with
  | object =>
    obtain ⟨_,method,ok⟩ := unpack ok
    obtain ⟨_,seen,ok⟩ := unpack ok
    cases ok
    exact ⟨_,made,checked_get (guarded method),checked_get (guarded seen)⟩
  | _ => cases ok

def mapped (h : Memory) (arg : ArrayCallback.Invocation) : Option Reply := do
  guard (decide (arg.callback = .object mapper))
  let [x,_,.object _] := arg.args | none
  return (.normal x,h)

def engine (base : ArraySearch.Ops State)
    (apply : Memory → ArrayCallback.Invocation → Option Reply) :=
  let a := ArrayFlat.engine .empty
  {a with callback := {a.callback with base:=base,invoke:=apply}}

def observe (h : Memory) (j : ObjectId) (want : Term) : Option Memory := do
  let (v,t) ← want.one false h
  guard (ArrayFlat.compare t (.object j) v)
  let o ← t.node j
  guard (decide (o.prototype = some arrayProto))
  guard (checkedField t arrayCtor (key "prototype") (.object arrayProto))
  return t

def Observed (h : Memory) (j : ObjectId) (want : Term) (t : Memory) :=
  ∃ v o, want.one false h = some (v,t) ∧ ArrayFlat.EqualElements t (.object j) v ∧
    t.node j = some o ∧ o.prototype = some arrayProto ∧
    Reads t arrayCtor (key "prototype") (.object arrayProto)

theorem observed {h j want t} (ok : observe h j want = some t) : Observed h j want t := by
  obtain ⟨⟨v,_⟩,made,ok⟩ := unpack ok
  obtain ⟨_,same,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,parent,ok⟩ := unpack ok
  obtain ⟨_,proto,ok⟩ := unpack ok
  cases ok
  exact ⟨v,o,made,ArrayFlat.compared (guarded same),node,
    of_decide_eq_true (guarded parent),checked_get (guarded proto)⟩
end JsProof.Test262.ArrayFlatLike
