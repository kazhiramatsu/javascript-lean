import Test262ArrayNeedleCall

/-!
A successful read and replay covers every assertion in order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayNeedle
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum number Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal wrappers)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected arrayProto arrayCtor objectCtor)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get)
open ArrayThis.Read (returned)
open ArrayDelete.Read (location)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName methodRef ops plain_ops)
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (quotient)
def run (l : Locals) : Memory → List Check → Option Memory
  | h,[] => some h
  | h,q::qs => do run l (← act l q h) qs

inductive Sequence (l : Locals) : Memory → List Check → Memory → Prop where
  | done : Sequence l h [] h
  | more : Acted l q h t → Sequence l t qs u → Sequence l h (q::qs) u

def Program.run (p : Program) : Option Memory := do
  let (l,h) ← init p.setup
  ArrayNeedle.run l h p.checks

def Complete (p : Program) (t : Memory) :=
  ∃ l h, Initialized p.setup l h ∧ Sequence l h p.checks t

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = false ∧ ∃ t, Complete p t

variable {p : Program} {h t : Memory} {helper : Bool} {l : Locals} {qs : List Check}

theorem sequence_iff : run l h qs = some t ↔ Sequence l h qs t := by
  constructor
  · intro ok
    induction qs generalizing h with
    | nil => cases ok;exact .done
    | cons q rest ih =>
      rw [run] at ok
      obtain ⟨_,ran,next⟩ := unpack ok
      exact .more (act_iff.mp ran) (ih next)
  · intro yes
    induction yes with
    | done => rfl
    | more ran _ ih =>
      rw [run,act_iff.mpr ran]
      exact ih

theorem run_iff : p.run = some t ↔ Complete p t := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,start,all⟩ := unpack ok
    exact ⟨_,_,initialize_iff.mp start,sequence_iff.mp all⟩
  · rintro ⟨_,_,start,all⟩
    rw [Program.run,initialize_iff.mpr start]
    exact sequence_iff.mpr all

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
end JsProof.Test262.ArrayNeedle
