import Test262ArrayCutExecute

/-!
The source-level result requires validation of every branch, including
the exact class of the caught exception where applicable.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCut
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

open ArrayEdge.Read (throwing)
open IteratorMutate (increment increased)

def run : Program → Option Memory
  | .large s => s.run
  | .insert c => c.run
  | .trace c => c.run

def verify (p : Program) := (run p).isSome

def Passed : Program → Prop
  | .large s => ∃ h, s.Rejected h
  | .insert c => ∃ t, c.Failed t
  | .trace c => ∃ t, c.Done t

variable {p : Program}

theorem sound (ok : verify p = true) : Passed p := by
  unfold verify at ok
  cases done : run p with
  | none => rw [done] at ok;cases ok
  | some t =>
    cases p with
    | large => exact ⟨t,rejected done⟩
    | insert => exact ⟨t,inserted done⟩
    | trace => exact ⟨t,ArrayCut.done done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (JsProof.Test262.script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayCut
