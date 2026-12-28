import Test262IteratorMapRun

/-!
The selected Script mode is shared by both the source binding and
the call semantics. A dual-mode result proves both executions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)


def Program.check (p : Program) (strict : Bool) := (p.run strict).isSome

def Program.both (p : Program) := p.check false && p.check true

theorem check_iff {p : Program} {strict : Bool} :
    p.check strict = true ↔ ∃ h, Passed p strict h := by
  rw [Program.check]
  constructor
  · intro ok
    cases hit : p.run strict with
    | none => rw [hit] at ok;cases ok
    | some h => exact ⟨_,run_iff.mp hit⟩
  · rintro ⟨_,done⟩
    rw [run_iff.mpr done];rfl

theorem both_iff {p : Program} :
    p.both = true ↔ ∀ m, ∃ h, Passed p m h := by
  rw [Program.both,Bool.and_eq_true,check_iff,check_iff]
  exact ⟨fun ok m => by cases m;exact ok.1;exact ok.2,fun all => ⟨all false,all true⟩⟩

theorem Passed.unique {p strict h t} (a : Passed p strict h) (b : Passed p strict t) : h = t :=
  Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p z, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p strict z

theorem pass {src header body : String} {ts : Tokens} {p : Program} {strict : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.check strict = true) : Pass strict (script strict src) := by
  obtain ⟨z,ran⟩ := check_iff.mp checked
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex strict,read,ran⟩

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : p.both = true) (mode : Bool) : Pass mode (script mode src) := by
  obtain ⟨z,ran⟩ := both_iff.mp checked mode
  exact ⟨ts,p,z,lexedWith lexAll bind comment lex mode,read,ran⟩
end JsProof.Test262.IteratorMap
