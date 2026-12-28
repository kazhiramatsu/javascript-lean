import Test262ArrayPrepareObserve

/-!
The verification decision covers each source assertion. Unsupported
input, a missing operation and exhaustion of the index budget cannot
supply a successful derivation. No callback reads this or arguments.
The sole unbound-name check applies to both Script modes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrepare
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
def Program.run : Program → Option Memory
  | .unresolved n m => missingArgument n m
  | .ordinary p => p.run

def Complete : Program → Memory → Prop
  | .unresolved n m,t => FailedArgument n m t
  | .ordinary p,t => Executed p t

def verify (helper : Bool) (p : Program) := !helper && p.run.isSome

def Passed (helper : Bool) (p : Program) :=
  helper = false ∧ ∃ t, Complete p t

variable {helper : Bool} {p : Program} {t : Memory}

theorem run_iff : p.run = some t ↔ Complete p t := by
  cases p with
  | unresolved => exact missing_iff
  | ordinary => exact execute_iff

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
end JsProof.Test262.ArrayPrepare
