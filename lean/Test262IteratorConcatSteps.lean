import Test262IteratorConcatStepsReturn

/-!
Each lexical invocation executes in order on the heap left by
its predecessor, including tracked iterator calls and return counts.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorConcatSteps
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
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorInner (extend mapActions)
open IteratorTrace (bump)
open IteratorBox.Driver (core byRequest property)
open Iteration.Helper (phase)
open IteratorTrace (helperProto)
open IteratorPlan (Binding)
open IteratorFrom (ObjectResult)
open IteratorTrace (reserve)
open IteratorConcat (Session initial installed begin ask)
open IteratorConcat (Payload)
open IteratorInner (privateKey remember)
open IteratorFrom (each each_iff Executed)


def withCount (n : Number) := setLocal initial "returnCalls" true (.primitive (.number n))

def Program.run : Program → Option Memory
  | .counted n xs => each IteratorConcatSteps.counted (withCount n) xs
  | .abrupt n r q xs => each (tracked n r q) initial xs
  | .noReturn r xs => each (without (shared r).1) (shared r).2 xs

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (z : Memory) : Prop :=
  match p with
  | .counted n xs => Executed counted (withCount n) xs z
  | .abrupt n r q xs => Executed (tracked n r q) initial xs z
  | .noReturn r xs => Executed (without (shared r).1) (shared r).2 xs z

variable {p : Program} {z h : Memory}

theorem run_iff : p.run = some z ↔ Passed p z := by
  cases p <;> exact each_iff

theorem check_iff : p.both = true ↔ ∃ z, Passed p z := by
  rw [Program.both]
  constructor
  · intro ok
    cases hit : p.run with
    | none => rw [hit] at ok;cases ok
    | some z => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem Passed.unique (a : Passed p h) (b : Passed p z) : h = z :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p z

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.IteratorConcatSteps
