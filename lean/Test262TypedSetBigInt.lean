import Test262TypedSetBigIntOrder

/-!
The helper supplies both BigInt constructors, excluding only immutable
factories. Every call uses the previously established target state.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetBigInt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)

open Assign (lengthKey indexKey)

open TypedSetGate (Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

open TypedSetPrimitive (State Memory)
open TypedColumn (lane)

def verify (p : Program) := (Family.big.elements true).all p.accepts

inductive All (p : Program) : List Factory → Prop where
  | done : All p []
  | next : Visits (Visit p · f) (Family.big.elements true) → All p fs → All p (f::fs)

def Passed (p : Program) := ∀ flags, All p (factories .mutable flags)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  intro flags
  have run : ∀ fs, (∀ f ∈ fs, f ∈ factories .mutable flags) → All p fs := by
    intro fs valid
    induction fs with
    | nil => exact .done
    | cons f fs ih =>
      refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun _ hit => valid _ (.tail _ hit))
      exact fun e seen => visit seen (valid f (.head _)) ((Values.checked_all _ _).mp ok e seen)
  exact run _ (fun _ hit => hit)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetBigInt
