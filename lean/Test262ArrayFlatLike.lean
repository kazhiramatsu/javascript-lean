import Test262ArrayFlatLikeFault
import Test262ArrayFlatLikeSparse

/-!
A single heap threads the source statements. Each certified sparse result has
the same full semantics as an index-by-index flatMap execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatLike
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

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reads Reply)
open ArrayFlatSpecies.Read (arrayTerm)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment)

def runEach {A : Type} (step : Memory → A → Option Memory) (h : Memory) :
    List A → Option Memory
  | [] => some h
  | a::xs => (step h a).bind fun t => runEach step t xs

inductive Each {A : Type} (check : Memory → A → Memory → Prop) :
    Memory → List A → Memory → Prop where
  | nil : Each check h [] h
  | cons : check h a t → Each check t xs z → Each check h (a::xs) z

theorem each {A : Type} {f : Memory → A → Option Memory} {c : Memory → A → Memory → Prop}
    {h xs z} (step : ∀ {t a u}, f t a = some u → c t a u) (ok : runEach f h xs = some z) :
    Each c h xs z := by
  induction xs generalizing h with
  | nil => cases ok;exact .nil
  | cons _ _ ih =>
    obtain ⟨_,done,ok⟩ := unpack ok
    exact .cons (step done) (ih ok)

def verify (helper : Bool) : Program → Bool
  | .failures xs => !helper && (runEach Reject.run initial xs).isSome
  | .sparse m tests => helper && (runEach (Attempt.run m) initial tests).isSome

def Passed (helper : Bool) : Program → Prop
  | .failures xs => helper = false ∧ ArrayFlat.HasMethod initial true (ascii "function") ∧
      ∃ z, Each Reject.Done initial xs z
  | .sparse m tests => helper = true ∧ ∃ z, Each (Attempt.Completed m) initial tests z

variable {helper : Bool} {p : Program}

theorem sound (ok : verify helper p = true) : Passed helper p := by
  cases p with
  | failures xs =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    cases done : runEach Reject.run initial xs with
    | none => rw [done] at ok;cases ok.2
    | some z => exact ⟨ok.1,ArrayFlat.available rfl,z,each rejected done⟩
  | sparse m tests =>
    rw [verify,Bool.and_eq_true] at ok
    cases done : runEach (Attempt.run m) initial tests with
    | none => rw [done] at ok;cases ok.2
    | some z => exact ⟨ok.1,z,each completed done⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,parsed,sound ok⟩
end JsProof.Test262.ArrayFlatLike
