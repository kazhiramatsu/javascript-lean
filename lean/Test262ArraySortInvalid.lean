import Test262ArraySortInvalidObserve

/-!
Comparator diagnostics discharging the entire synchronous Script.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortInvalid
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
open ArrayEdge.Read (throwing)
open ArraySort (Method Executes)

def verify (p : Program) := p.check p.body

def Passed (p : Program) :=
  p.Links ∧ p.Assertions p.body ∧
  Get barrier p.initial control lengthKey (.object control) p.initial.nodes.length
    (ArrayCopy.raise ArrayCopy.testProto p.initial) ∧
  let ex := exception ArrayCopy.testProto p.initial
  Executes ops p.initial ⟨p.body.method,.object control,.undef⟩ (.throwValue ex.1,ex.2) 0 ∧
    freshError ex.2 ex.1 ArrayCopy.testProto = true

variable {p : Program}

theorem sound (ok : verify p = true) : Passed p :=
  ⟨links p,assertions ok,getter_throws p,(if_undefined p _).2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArraySortInvalid
