import Test262ArrayHookObserve

/-!
A source certificate retains both the exact throw site and observations.
The same proof applies in strict and non-strict Script modes.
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

def complete (p : Program) : Option Memory := do
  let h ← p.setup
  let t ← p.run h
  p.observe t

def verify (p : Program) := (complete p).isSome

def Passed (p : Program) : Prop :=
  ∃ h t u, Installed p h ∧ Failed p h t ∧ Observed p t u

variable {p : Program}

theorem sound (ok : verify p = true) : Passed p := by
  unfold verify at ok
  cases done : complete p with
  | none => rw [done] at ok;cases ok
  | some u =>
    obtain ⟨h,made,rest⟩ := unpack done
    obtain ⟨t,failed,after⟩ := unpack rest
    exact ⟨h,t,u,installed made,ran failed,observed after⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayHook
