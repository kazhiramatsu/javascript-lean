import Test262ArrayBorrowBoolean

/-!
Respect helper dependencies and both source modes. Run every statement
against its predecessor's result, including caught errors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBorrow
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

def verify (helper : Bool) : Program → Bool
  | .ends xs => !helper && !xs.isEmpty && (next edit ends xs).isSome
  | .sort xs => !helper && !xs.isEmpty && (next sort sorting xs).isSome
  | .booleans xs => helper && xs.any compared && (next action blank xs).isSome

def Passed (helper : Bool) : Program → Prop
  | .ends xs => helper = false ∧ xs ≠ [] ∧ ∃ t, Ran Edited ends xs t
  | .sort xs => helper = false ∧ xs ≠ [] ∧ ∃ t, Ran Sorted sorting xs t
  | .booleans xs => helper = true ∧ xs.any compared = true ∧ ∃ t, Ran Effect blank xs t

variable {p : Program} {helper : Bool}

theorem completed {α : Type} {f : Memory → α → Option Memory}
    {rel : Memory → α → Memory → Prop} {xs : List α} {h : Memory}
    (step : ∀ {h c t}, f h c = some t → rel h c t)
    (ok : (next f h xs).isSome = true) : ∃ t, Ran rel h xs t := by
  cases ran : next f h xs with
  | some => exact ⟨_,threaded step ran⟩
  | none => rw [ran] at ok;cases ok

theorem sound (ok : verify helper p = true) : Passed helper p := by
  cases p with
  | ends xs =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at ok
    exact ⟨ok.1.1,fun eq => (by rw [eq] at ok;cases ok.1.2),completed edited ok.2⟩
  | sort xs =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at ok
    exact ⟨ok.1.1,fun eq => (by rw [eq] at ok;cases ok.1.2),completed sorted ok.2⟩
  | booleans xs =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact ⟨ok.1.1,ok.1.2,completed effected ok.2⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayBorrow
