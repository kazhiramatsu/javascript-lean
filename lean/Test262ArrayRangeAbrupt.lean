import Test262ArrayRangeAbruptFrozen

/-!
Require all earlier operations in the script to complete normally.
Finish each assertion in order with the selected error kind.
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

def runProgram : Program → Option Memory
  | .moving m => do
    return (← operate initial m.receiver "copyWithin" methodId
      (copy m.receiver m.target m.fromIndex) m.error).2
  | .filling d o expected => do
    let h ← frozen [] "fill" fillId .fill [.primitive d]
    return (← operate h o "fill" fillId (fill o) expected).2
  | .reverse d => frozen [some d] "reverse" reverseId .reverse []
  | .prepend d => prepend d

def verify (p : Program) := (runProgram p).isSome

def Passed : Program → Prop
  | .moving m => ∃ out, Completed initial m.receiver "copyWithin" methodId
      (copy m.receiver m.target m.fromIndex) m.error out
  | .filling d o expected => ∃ h out,
      Frozen [] "fill" fillId .fill [.primitive d] h ∧
      Completed h o "fill" fillId (fill o) expected out
  | .reverse d => ∃ t, Frozen [some d] "reverse" reverseId .reverse [] t
  | .prepend d => ∃ t, Denied d t

variable {p : Program}

theorem sound (ok : verify p = true) : Passed p := by
  unfold verify at ok
  cases ran : runProgram p with
  | none => rw [ran] at ok;cases ok
  | some u =>
    cases p with
    | moving =>
      obtain ⟨_,done,_⟩ := unpack ran
      exact ⟨_,completed done⟩
    | filling =>
      obtain ⟨_,empty,rest⟩ := unpack ran
      obtain ⟨_,done,_⟩ := unpack rest
      exact ⟨_,_,stopped empty,completed done⟩
    | reverse => exact ⟨_,stopped ran⟩
    | prepend => exact ⟨_,prepend_failed ran⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayRangeAbrupt
