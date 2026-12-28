import Test262IteratorMutateRun

/-!
Read all source and require complete operational derivations.
Scripts pass in both modes. The two callbacks observing this supply
the same explicit object in both modes. Neither callback with omitted
thisArg examines its function receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMutate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCopy.Read (endAssertion)
open IteratorCells (Elements PropertiesList Observation Memory State)
open IteratorCells.Read (binding value declaration Atoms pairs)
open IteratorBuild.Read (small equal expected)
open IteratorMap.Read (copy)
open IteratorCells (realm plain literal fields sized layout)
open Compound.ArithmeticNumber (sum product quotient)
open IteratorCells.Id (source control global mapFn)


abbrev ResultState := IteratorCells.End

def Program.run (p : Program) : Option ResultState := do
  let out ← copyRun p
  guard (acceptedResult p out)
  return out

def Program.both (p : Program) := p.run.isSome

structure Passed (p : Program) (z : ResultState) : Prop where
  ran : copyRun p = some z
  derivation : ArrayFrom.Runs p.context p.ops (initial p) .start z
  observed : acceptedResult p z = true

variable {p : Program} {h z : ResultState}

theorem run_iff : p.run = some z ↔ Passed p z := by
  constructor
  · intro ok
    obtain ⟨_,ran,rest⟩ := unpack ok
    obtain ⟨_,held,done⟩ := unpack rest
    cases done
    exact ⟨ran,ArrayFrom.sound ran,guarded held⟩
  · intro ok
    refine repack ok.ran ?_
    rw [ok.observed]
    rfl

theorem Passed.agrees (ok : Passed p z) :
    ∃ limit, ∀ budget, limit ≤ budget →
      ArrayFrom.run p.context p.ops budget (initial p) .start = some z :=
  ok.derivation.complete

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
end JsProof.Test262.IteratorMutate
