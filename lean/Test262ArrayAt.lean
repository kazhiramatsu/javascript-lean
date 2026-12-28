import Test262ArrayAtRun

/-!
The same checks cover both Script modes. No ambient bindings, indices
on prototypes, or modified built-ins are assumed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (array value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open Assignments (ascii)

def verify (p : Program) := p.run.isSome
def Passed (p : Program) := ∃ t, Complete p t

variable {p : Program}

theorem verify_iff : verify p = true ↔ Passed p := by
  constructor
  · intro ok
    unfold verify at ok
    cases hit : p.run with
    | none => rw [hit] at ok;cases ok
    | some t => exact ⟨t,run_iff.mp hit⟩
  · rintro ⟨t,ok⟩
    rw [verify,run_iff.mpr ok]
    rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,verify_iff.mp checked⟩
end JsProof.Test262.ArrayAt
