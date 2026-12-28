import Test262ArrayCopyChecks

/-!
Closed candidates check the declared harness requirements as well as
both strictness variants. A missing case always rejects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopy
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

def Program.test : Program → Bool
  | .nullish xs => !xs.isEmpty && xs.all ArrayCopy.nullish
  | .species xs a ys b => ArrayCopy.species xs a ys b
  | .width xs => !xs.isEmpty && xs.all Sized.run
  | .abrupt xs d => ArrayCopy.abrupt xs d

def Program.Passed : Program → Prop
  | .nullish xs => xs ≠ [] ∧ ∀ p ∈ xs, TypeError p
  | .species xs a ys b => ∃ i u j v, First xs a i u ∧ Second u ys b j v
  | .width xs => xs ≠ [] ∧ ∀ p ∈ xs, p.Passed
  | .abrupt xs d => Abrupt xs d

def verify (helper : Bool) (p : Program) := decide (p.helper = helper) && p.test
def Passed (helper : Bool) (p : Program) := p.helper = helper ∧ p.Passed

variable {p : Program} {helper : Bool}

theorem sound (ok : verify helper p = true) : Passed helper p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_iff] at ok
  obtain ⟨matchesHelper,test⟩ := ok
  refine ⟨matchesHelper,?_⟩
  cases p with
  | nullish xs =>
    rw [Program.test,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at test
    exact ⟨fun eq => (by rw [eq] at test;cases test.1),fun x member => nils (test.2 x member)⟩
  | species => exact both test
  | width xs =>
    rw [Program.test,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at test
    exact ⟨fun eq => (by rw [eq] at test;cases test.1),fun x member => sized (test.2 x member)⟩
  | abrupt => exact user test

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayCopy
