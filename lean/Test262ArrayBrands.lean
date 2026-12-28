import Test262ArrayBrandsTrace
import Test262ArrayBrandsJSON

/-!
Allocate the receiver once. When a second declaration is present,
run its predicate with the heap left by the first call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBrands
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (stringProto objectCtor)
open ArrayInherited (lookup)
open ArrayCallback (Event Executes)

def secondId := expected

theorem distinct : mapFn ≠ secondId := by decide

def Program.run (p : Program) : Option Memory := do
  let h ← setup p.method p.receiver
  let tr ← drive p mapFn p.first h
  match p.second with
  | none => return tr.heap
  | some b => return (← drive p secondId b tr.heap).heap

def Complete (p : Program) (after : Memory) :=
  ∃ h tr, setup p.method p.receiver = some h ∧ Checked p mapFn p.first h tr ∧
    match p.second with
    | none => tr.heap = after
    | some b => ∃ second, Checked p secondId b tr.heap second ∧ second.heap = after

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = false ∧ ∃ t, Complete p t

variable {p : Program} {r : Memory} {helper : Bool}

theorem run_iff : p.run = some r ↔ Complete p r := by
  constructor
  · intro ok
    obtain ⟨h,init,rest⟩ := unpack ok
    obtain ⟨tr,start,done⟩ := unpack rest
    refine ⟨_,_,init,drive_iff.mp start,?_⟩
    cases more : p.second with
    | none => rw [more] at done; cases done; rfl
    | some b =>
      rw [more] at done
      obtain ⟨second,seen,last⟩ := unpack done
      cases last
      exact ⟨second,drive_iff.mp seen,rfl⟩
  · rintro ⟨h,tr,init,start,last⟩
    rw [Program.run,init]
    dsimp only [Bind.bind,Option.bind]
    rw [drive_iff.mpr start]
    dsimp only [Bind.bind,Option.bind]
    cases more : p.second with
    | none => rw [more] at last;cases last;rfl
    | some b =>
      rw [more] at last
      obtain ⟨second,seen,rfl⟩ := last
      dsimp only
      rw [drive_iff.mpr seen]
      rfl

theorem verify_iff : verify helper p = true ↔ Passed helper p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨ok,done⟩
    cases hit : p.run with
    | none => rw [hit] at done; cases done
    | some t => exact ⟨ok,t,run_iff.mp hit⟩
  · rintro ⟨ok,t,done⟩
    rw [run_iff.mpr done]
    exact ⟨ok,rfl⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verify_iff.mp checked⟩
end JsProof.Test262.ArrayBrands
