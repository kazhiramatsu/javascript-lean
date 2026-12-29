import Test262ArraySortAbortRead
import Test262ArraySortAbortCatch

/-!
Host assumption diagnostics. The ordinary and borrowed readers
select distinct helper contracts. Each callback result universally
quantifies over effective comparison schedules above the threshold.
Read failures carry no comparison-count assumption.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortAbort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned bool)
open ArrayThis (checkedField checked_get methodId)
open ArrayPrepare (callId)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed Large active trace)
open TypedArrays.Order (Query)

def Program.execute : Program → Option Memory
  | .direct a b => raises ArrayCopy.inactive sort .direct (sample a b)
  | .borrowed p => p.check
  | .repeated p => p.check
  | .inherited p s => ArraySortAbort.inherited p s

def Program.Observed (z : Memory) : Program → Prop
  | .direct a b => Raises ArrayCopy.inactive sort .direct (sample a b) z
  | .borrowed p => p.Passed z
  | .repeated p => p.Both z
  | .inherited p s => Inherited p s z

def verify (helper : Bool) (p : Program) := decide (p.helper = helper) && p.execute.isSome
def Passed (helper : Bool) (p : Program) := p.helper = helper ∧ ∃ t, p.Observed t

theorem executed {p : Program} {z} (ok : p.execute = some z) : p.Observed z := by
  cases p with
  | direct a b => exact thrown ok
  | borrowed p => exact Observers.observed ok
  | repeated p => exact Sequenced.both ok
  | inherited p s => exact inherited_ok ok

theorem sound {p helper} (ok : verify helper p = true) : Passed helper p := by
  obtain ⟨profile,good⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true profile,?_⟩
  cases ran : p.execute with
  | none => rw [ran] at good;cases good
  | some z => exact ⟨z,executed ran⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helper p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helper : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify helper p = true) (mode : Bool) : Pass helper mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩

end JsProof.Test262.ArraySortAbort
