import Test262IteratorInnerLevels

/-!
Script-level verdicts for one-layer flatMap behavior. Capture one
program and replay each fallback member with the previous heap.
The identity case reads the source array again after consumption.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorInner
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

def Program.run : Program → Option Memory
  | .repeatValues g array i xs => repeatRun g array i xs
  | .identity ms => level ms
  | .fallback g h items => IteratorFrom.each (oneFallback g h) IteratorFrom.initial items

def Program.both (p : Program) := p.run.isSome

def Passed (p : Program) (z : Memory) : Prop :=
  match p with
  | .repeatValues g array i xs => repeatRun g array i xs = some z
  | .identity ms => level ms = some z ∧ ∃ a t i, IteratorBox.Driver.compare a t i (.object i)
      (poisoned IteratorFrom.initial ms).1 = some z
  | .fallback g h items => IteratorFrom.Executed (oneFallback g h) IteratorFrom.initial items z

variable {p : Program} {h z : Memory}

theorem run_iff : p.run = some z ↔ Passed p z := by
  cases p with
  | repeatValues => rfl
  | identity => exact ⟨fun ok => ⟨ok,preserved ok⟩,And.left⟩
  | fallback => exact IteratorFrom.each_iff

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
end JsProof.Test262.IteratorInner
