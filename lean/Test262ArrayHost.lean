import Test262ArrayHostCall

/-!
Evaluate the assertions in source order. A successful search
returns the actual state used by the next call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHost
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (eq3 returned)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open IteratorCells.Id (numberProto objectCtor errorProto)
open ArrayDelete.Read (location)
open Defaults (Formal arity)
open ArraySearch (Method Ops Trail Request)
open ArraySearch.Gap (Replayed Plain)

def run (host : Host) : Memory → List Query → Option Memory
  | h,[] => some h
  | h,q::qs => do run host (← execute host q h) qs

inductive Sequence (host : Host) : Memory → List Query → Memory → Prop where
  | done : Sequence host h [] h
  | more : Searched host q h t → Sequence host t qs u → Sequence host h (q::qs) u

def Program.run (p : Program) : Option Memory := do
  let h ← setup p.host
  ArrayHost.run p.host h p.queries

def Complete (p : Program) (t : Memory) :=
  ∃ h, setup p.host = some h ∧ Sequence p.host h p.queries t

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome
def Passed (helper : Bool) (p : Program) := helper = false ∧ ∃ t, Complete p t

variable {p : Program} {h t : Memory} {helper : Bool} {host : Host} {qs : List Query}

theorem sequence_iff : run host h qs = some t ↔ Sequence host h qs t := by
  constructor
  · intro ok
    induction qs generalizing h with
    | nil => cases ok;exact .done
    | cons q rest ih =>
      rw [run] at ok
      obtain ⟨_,ran,next⟩ := unpack ok
      exact .more (acted_iff.mp ran) (ih next)
  · intro yes
    induction yes with
    | done => rfl
    | more ran _ ih =>
      rw [run,acted_iff.mpr ran]
      exact ih

theorem run_iff : p.run = some t ↔ Complete p t := by
  constructor
  · intro ok
    obtain ⟨_,start,all⟩ := unpack ok
    exact ⟨_,start,sequence_iff.mp all⟩
  · rintro ⟨_,start,all⟩
    rw [Program.run,start]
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
end JsProof.Test262.ArrayHost
