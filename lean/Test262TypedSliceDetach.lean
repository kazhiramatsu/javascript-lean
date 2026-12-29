import Test262TypedSliceDetachRun
import Test262TypedSliceDetachRead

/-!
Bind the whole source to every selected mutable factory and constructor,
both Script modes and all asserted observations. No bytes are copied in a
successful case, so endian order is immaterial.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrays.Window (Span Transfer)
open TypedArrays.Species (Arguments Sufficient Produced)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Detached)
open TypedSpecies (Memory sourceBuffer outputBuffer resultId initial customId)
open SpeciesConstructor (Selected)
open TypedSpan (Every every)

def verify (p : Program) := (p.family.elements true).all (legal p)

def Passed (p : Program) : Prop :=
  ∀ flags : Features, ∀ half,
    Every (fun f => Visits (fun e => ScenarioOK p e f) (p.family.elements half))
      (TypedArraySetup.factories .mutable flags)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  intro flags half
  apply every
  intro f member
  apply TypedArrayFamily.visits_iff.mpr
  intro e seen
  have full : e ∈ p.family.elements true :=
    (p.family.admitted e true).mpr ⟨((p.family.admitted e half).mp seen).1,.inl rfl⟩
  exact case_ok ((checked_all _ _).mp ok e full) member

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSliceDetach
