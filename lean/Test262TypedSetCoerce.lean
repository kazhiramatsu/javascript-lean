import Test262TypedSetCoerceRun

/-!
The actual target uses a numeric length, even on rows where
the expected value is produced by a shared or resizable factory.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout target targetId)
open KeyedTable.Read (Reader take text datum)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open TypedCallback.Read (family binding same finish)
open TypedSetStore (Hooks State Memory)
open TypedArrays.Transfer (Context End Ops Runs)
open TypedSetStore (Concrete Representative image)
open TypedSetGate (isBig)
open TypedArrayIndex (Sample Prepared)
def Passed (p : Program) : Prop :=
  ∀ flags half, ∀ f ∈ factories .mutable flags, Visits (Instance p f) (p.kind.elements half)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  intro flags half f choice
  exact TypedArrayFamily.visits_iff.mpr fun _ seen => invoked ok seen choice

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetCoerce
