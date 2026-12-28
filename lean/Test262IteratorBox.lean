import Test262IteratorBoxRun

/-!
The strict and non-strict Script cases use different this-binding
rules for the source-defined Number generator. Both are checked
even when their final primitive sequences agree.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBox
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)

def Program.run (mode : Bool) : Program → Option Memory
  | .flat g n x y xs => flatten mode g n x y xs
  | .from _ n x test s xs a b => fromScript mode n x test s xs a b

def Program.check (mode : Bool) (p : Program) := (p.run mode).isSome
def Program.both (p : Program) := p.check false && p.check true

def Passed (mode : Bool) (z : Memory) : Program → Prop
  | .flat g n x y xs => Flattened mode g n x y xs z
  | .from _ n x test s xs a b => FromScript mode n x test s xs a b z

variable {p : Program} {mode : Bool} {z t : Memory}

theorem run_iff : p.run mode = some z ↔ Passed mode z p := by
  cases p with
  | flat => exact flatten_iff
  | «from» => exact from_iff

theorem Passed.unique (one : Passed mode z p) (two : Passed mode t p) : z = t :=
  Option.some.inj ((run_iff.mpr one).symm.trans (run_iff.mpr two))

theorem check_iff : p.check mode = true ↔ ∃ z, Passed mode z p := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run mode with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem both_iff : p.both = true ↔ ∀ strict, ∃ z, Passed strict z p := by
  rw [Program.both,Bool.and_eq_true,check_iff,check_iff]
  constructor
  · rintro ⟨a,b⟩ strict
    cases strict with
    | false => exact a
    | true => exact b
  · exact fun ok => ⟨ok false,ok true⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed strict z p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := both_iff.mp checked mode
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.IteratorBox
