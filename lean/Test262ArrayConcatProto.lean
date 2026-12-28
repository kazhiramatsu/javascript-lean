import Test262ArrayConcatProtoRun

/-!
The equality of the prototype projections at entry and exit is part of
the successful source certificate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProto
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
open Defaults (Formal arity)

def Program.run (p : Program) : Option Memory := do
  guard (p.first.valid && hasTest p.body)
  let z ← exec p.first.kind (initial p.first) p.body
  guard (decide (z.node p.first.kind.proto = some (parent p.first.kind)))
  return z

def Program.Completed (p : Program) (z : Memory) :=
  p.first.valid = true ∧ (∃ c, Step.test c ∈ p.body) ∧
    Steps p.first.kind (initial p.first) p.body z ∧
    z.node p.first.kind.proto = (initial p.first).node p.first.kind.proto

theorem completed {p : Program} {z} (ok : p.run = some z) : p.Completed z := by
  obtain ⟨_,yes,ok⟩ := unpack ok
  obtain ⟨_,ran,ok⟩ := unpack ok
  obtain ⟨_,clean,ok⟩ := unpack ok
  cases ok
  obtain ⟨body,tests⟩ := Bool.and_eq_true_iff.mp (guarded yes)
  exact ⟨body,witness tests,executed ran,
    (of_decide_eq_true (guarded clean)).trans (installed p.first).2.2.symm⟩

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
end JsProof.Test262.ArrayConcatProto
