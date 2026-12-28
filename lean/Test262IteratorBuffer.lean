import Test262IteratorBufferRun

/-!
A proof includes existence of concrete stores in both byte orders
and uniform success for every permitted choice of bytes. No expected
assertion value participates in the conversion of an input element.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuffer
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
open IteratorIndexed (Method Level Engine State initial layout base invoke request inherited)
open KeyedTable.Read (number)
open TypedArrays (Fixed Element)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell)
open DataViews (Bytes zeros)
def Program.run (p : Program) : Option State := do
  let s ← prepare p
  execute (compact s.view s.cells) s.state p.body

def Passed (p : Program) (z : State) : Prop :=
  ∃ s, prepare p = some s ∧ Steps (compact s.view s.cells) s.state p.body z ∧
    ∀ little,
      (∃ bytes, Writes s.view little 0 p.contents s.cells zeros bytes) ∧
      ∀ bytes, Writes s.view little 0 p.contents s.cells zeros bytes →
        Steps (physical s.view little bytes) s.state p.body z

def Program.both (p : Program) := p.run.isSome
variable {p : Program} {z h : State}

theorem run_iff : p.run = some z ↔ Passed p z := by
  constructor
  · intro ok
    obtain ⟨s,made,ran⟩ := unpack ok
    have steps := steps_iff.mp ran
    exact ⟨_,made,steps,fun little =>
      ⟨filled made little,fun _ memory => steps.transfer memory.refines⟩⟩
  · rintro ⟨_,made,steps,_⟩
    exact repack made (steps_iff.mpr steps)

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
end JsProof.Test262.IteratorBuffer
