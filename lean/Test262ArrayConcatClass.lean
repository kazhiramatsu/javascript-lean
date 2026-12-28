import Test262ArrayConcatClassAnswer

/-!
Use the complete constructor body and preserve allocations between the
call, the bound result and assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatClass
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
open ArrayConcatCreate (protoKey resolved Resolved resolved_ok)
open Arguments.Apply (callArray Called)

def Program.run (p : Program) : Option Memory := do
  let h ← p.construct
  let (i,u) ← p.invoke h
  p.inspect u i

def Program.Completed (p : Program) (z : Memory) :=
  ∃ h i t, p.Constructed h ∧ p.Invoked h i t ∧ p.Inspected t i z

theorem completed {p : Program} {z} (ok : p.run = some z) : p.Completed z := by
  obtain ⟨h,created,ok⟩ := unpack ok
  obtain ⟨⟨i,u⟩,call,ok⟩ := unpack ok
  exact ⟨h,i,u,constructed created,invoked call,inspected ok⟩

def verify (p : Program) := p.run.isSome

def Passed (p : Program) := ∃ z, p.Completed z

variable {p : Program}

theorem sound (ok : verify p = true) : Passed p := by
  unfold verify at ok
  cases done : p.run with
  | none => rw [done] at ok;cases ok
  | some z => exact ⟨z,completed done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayConcatClass
