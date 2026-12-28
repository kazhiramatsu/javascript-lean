import Test262IteratorIndexedSetup

/-!
Only a full lexical and grammatical match, followed by an execution
of all statements and all comparisons, establishes the Script claim.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorIndexed
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)

def Program.run : Program → Option World
  | .iterate xs m body => do
    let s ← begin xs m
    let z ← execute s body
    return z.active.heap
  | .child xs m => do IteratorIndexed.child (← begin xs m)
  | .prototype input m => checkParent input m
  | .fails xs => failures initial xs

def Passed (p : Program) (z : World) : Prop :=
  match p with
  | .iterate xs m body => ∃ s t, begin xs m = some s ∧ Steps s body t ∧ t.active.heap = z
  | .child xs m => ∃ s, begin xs m = some s ∧ child s = some z
  | .prototype input m => checkParent input m = some z
  | .fails xs => Fails initial xs z

def Program.both (p : Program) := p.run.isSome
variable {p : Program} {z h : World}

theorem run_iff : p.run = some z ↔ Passed p z := by
  cases p with
  | iterate xs m body =>
    constructor
    · intro ok
      obtain ⟨s,made,rest⟩ := unpack ok
      obtain ⟨t,ran,eq⟩ := unpack rest
      exact ⟨_,_,made,steps_iff.mp ran,Option.some.inj eq⟩
    · rintro ⟨_,_,made,ran,rfl⟩
      exact repack made (repack (steps_iff.mpr ran) rfl)
  | child => exact Assign.bind_some_iff
  | prototype => rfl
  | fails => exact failures_iff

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
end JsProof.Test262.IteratorIndexed
