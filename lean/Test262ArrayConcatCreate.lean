import Test262ArrayConcatCreateProbe

/-!
Require the property helper for every destructive probe and keep the
prototype-absence check in a dependency-free Script profile.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatCreate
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
open IteratorCells.Id (numberProto)

def run (old : Nat) (a : Input) : Option Memory := do
  let h ← setup old
  let (i,t) ← invoke h old a
  probe a old t i

def Completed (old : Nat) (a : Input) (z : Memory) :=
  ∃ h i t, Installed old h ∧ Invoked h old a i t ∧ Probed a old t i z

theorem completed {old a z} (ok : run old a = some z) : Completed old a z := by
  obtain ⟨h,start,ok⟩ := unpack ok
  obtain ⟨⟨i,t⟩,call,ok⟩ := unpack ok
  exact ⟨h,i,t,installed start,invoked call,probed ok⟩

def verify (helper : Bool) : Program → Bool
  | .missingPrototype => !helper && noPrototype initial
  | .inherited old a => helper && (run old a).isSome

def Passed (helper : Bool) : Program → Prop
  | .missingPrototype =>
    helper = false ∧ Resolved initial ∧ Reads initial methodId protoKey .undef
  | .inherited old a => helper = true ∧ ∃ z, Completed old a z

variable {helper : Bool} {p : Program}

theorem sound (ok : verify helper p = true) : Passed helper p := by
  cases p with
  | missingPrototype =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨ok.1,builtin.1,builtin.2.2.2⟩
  | inherited old a =>
    rw [verify,Bool.and_eq_true] at ok
    cases done : run old a with
    | none => rw [done] at ok;cases ok.2
    | some z => exact ⟨ok.1,z,completed done⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayConcatCreate
