import Test262ArrayAlphabetObserve

/-!
Full synchronous Script binding including all loop iterations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAlphabet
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

open ArraySort (SortKey Keyer)
open ArrayFlat (Reply Reads)

def Program.run (p : Program) : Option Memory := do
  let h ← p.objects
  let g ← install h p.record
  let t ← p.execute g
  let z ← checkTag t p.record
  guard (p.checked z)
  return z

def Program.Completed (p : Program) (z : Memory) :=
  ∃ h g t, p.objects = some h ∧ Installed h g p.record ∧
    p.Executed g t ∧ Tagged t z p.record ∧ p.Compared z

theorem complete {p : Program} {z} (ok : p.run = some z) : p.Completed z := by
  obtain ⟨h,start,ok⟩ := unpack ok
  obtain ⟨g,setup,ok⟩ := unpack ok
  obtain ⟨t,sort,ok⟩ := unpack ok
  obtain ⟨_,tag,ok⟩ := unpack ok
  obtain ⟨_,valid,ok⟩ := unpack ok
  cases ok
  exact ⟨h,g,t,start,installed setup,executed sort,tagged tag,compared (guarded valid)⟩

def verify (p : Program) := p.run.isSome

def Passed (p : Program) := ∃ z, p.Completed z

variable {p : Program}

theorem sound (ok : verify p = true) : Passed p := by
  unfold verify at ok
  cases done : p.run with
  | none => rw [done] at ok;cases ok
  | some z => exact ⟨z,complete done⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayAlphabet
