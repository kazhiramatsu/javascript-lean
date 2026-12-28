import Test262ArrayConcatProxyRevocation
import Test262ArrayConcatProxyRun

/-!
Bind the complete Script and its expected outcomes to the checked run.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProxy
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
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads)
open Proxies (Link)

def verify (p : Program) := hasTest p && (run {} initial p).isSome
def Passed (p : Program) :=
  (∃ c goal, Action.check c goal ∈ p) ∧ ∃ z, Steps {} initial p z

variable {p : Program}

theorem sound (ok : verify p = true) : Passed p := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨witness a,?_⟩
  cases done : run {} initial p with
  | none => rw [done] at b;cases b
  | some z => exact ⟨z,ran done⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayConcatProxy
