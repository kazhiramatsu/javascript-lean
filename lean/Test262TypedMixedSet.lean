import Test262TypedMixedSetVerify
import Test262IteratorFragments

/-!
One byte order governs both the probe and the full assertion table.
Every mutable helper visits all numeric element types in its roster.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedMixedSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedStaticStore (record)
open TypedArrayStates (bufferId targetId)
open TypedSetGate.Id (typedSrc)
open ByteConversions (Column atIndex)
open TypedArrayIndex (Snapshot Filled exactCell converted region)
open TypedArrayResize (format)
open TypedSetCopy (Contents Pair)
open TypedSetTables (Initialized Supply Policy)
open DataViews (Bytes zeros)
open TypedArrays.Species (big)
open TypedSetSameResize (OwnWrite)
open TypedSetTables (recode ops active)
open TypedArrays.Transfer (Runs remote typed_success)


structure Passed (p : Program) : Prop where
  little : unique p.tables.little = true
  big : unique p.tables.big = true
  detect : ∀ le, Endian.Detected le
  complete : ∀ flags : Features, ∀ half le,
    TypedSpan.Every (fun f => Visits (fun e => Completed p e le f)
      (Family.numeric.elements half)) (Policy.mutable.visits flags)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,ready,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨shape,left⟩,right⟩,all⟩ := ok
  refine ⟨left,right,Endian.detected,fun _ half le => TypedSpan.every ?_⟩
  intro f selected
  apply TypedArrayFamily.visits_iff.mpr
  intro e visit
  have family := ((Family.numeric.admitted e half).mp visit).1
  have seen := (Family.numeric.admitted e true).mpr ⟨family,.inl rfl⟩
  have checks := Bool.and_eq_true_iff.mp ((Values.checked_all _ _).mp all e seen)
  apply completed shape family selected
  cases le
  · exact checks.2
  · exact checks.1

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩
end JsProof.Test262.TypedMixedSet
