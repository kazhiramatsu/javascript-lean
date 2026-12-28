import Test262ArrayIncludesObserve

/-!
In the two effectful scripts the checks run in source order.
The nullish case stops before the length read in each function
passed to assert.throws, without entering a callback.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIncludes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool eq3)
open ArrayPrepare.Read (small raises endRaises)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)

variable {α : Type}
abbrev Action (α : Type) := Memory → α → Option Memory
abbrev Step (α : Type) := Memory → α → Memory → Prop

def run (f : Action α) : Memory → List α → Option Memory
  | h,[] => some h
  | h,x::xs => do run f (← f h x) xs

inductive Sequence (step : Step α) : Memory → List α → Memory → Prop where
  | done : Sequence step h [] h
  | more : step h x u → Sequence step u xs t → Sequence step h (x::xs) t

theorem sequence_iff {f : Action α} {step : Step α}
    (one : ∀ {h x t}, f h x = some t ↔ step h x t)
    {h t : Memory} {xs : List α} : run f h xs = some t ↔ Sequence step h xs t := by
  constructor
  · intro ok
    induction xs generalizing h with
    | nil => cases ok;exact .done
    | cons x xs ih =>
      rw [run] at ok
      obtain ⟨_,first,rest⟩ := unpack ok
      exact .more (one.mp first) (ih rest)
  · intro allDone
    induction allDone with
    | done => rfl
    | more first _ ih => rw [run];exact repack (one.mpr first) ih

def blank := base (variableSlot plain (key "obj") .undef)

def Program.run : Program → Option Memory
  | .nullish xs => do
    guard (originalAccess && xs.all failEarly)
    return original
  | .proxy a xs => ArrayIncludes.run (logged a) start xs
  | .accessor e xs field => do
    let t ← ArrayIncludes.run (clean e) blank xs
    guard (observe t field)
    return t

def Complete : Program → Memory → Prop
  | .nullish xs,t => originalAccess = true ∧ (∀ x, x ∈ xs → Early x) ∧ t = original
  | .proxy a xs,t => Sequence (LoggedCall a) start xs t
  | .accessor e xs field,t => Sequence (FreshCall e) blank xs t ∧ observe t field = true

def verify (helper : Bool) (p : Program) := decide (helper = p.helper) && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = p.helper ∧ ∃ t, Complete p t

variable {p : Program} {helper : Bool} {t : Memory}

theorem early_all (xs : List (Datum × Datum)) : xs.all failEarly = true ↔ ∀ x, x ∈ xs → Early x := by
  rw [Values.checked_all failEarly xs]
  exact ⟨fun ok x hit => early_iff.mp (ok _ hit),fun ok x hit => early_iff.mpr (ok _ hit)⟩

theorem run_iff : p.run = some t ↔ Complete p t := by
  cases p with
  | nullish xs =>
    constructor
    · intro ok
      obtain ⟨_,check,last⟩ := unpack ok
      cases last
      obtain ⟨first,allDone⟩ := Bool.and_eq_true_iff.mp (guarded check)
      exact ⟨first,(early_all xs).mp allDone,rfl⟩
    · rintro ⟨first,allDone,rfl⟩
      exact repack (GeneratorMeta.entrust (Bool.and_eq_true_iff.mpr
        ⟨first,(early_all xs).mpr allDone⟩)) rfl
  | proxy a xs => exact sequence_iff logged_iff
  | accessor e xs field =>
    constructor
    · intro ok
      obtain ⟨_,ran,rest⟩ := unpack ok
      obtain ⟨_,check,last⟩ := unpack rest
      cases last
      exact ⟨(sequence_iff clean_iff).mp ran,guarded check⟩
    · rintro ⟨steps,check⟩
      exact repack ((sequence_iff clean_iff).mpr steps) (repack (GeneratorMeta.entrust check) rfl)

theorem verify_iff : verify helper p = true ↔ Passed helper p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_iff]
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
end JsProof.Test262.ArrayIncludes
