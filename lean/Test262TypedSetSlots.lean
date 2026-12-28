import Test262TypedSetSlotsVisit

/-!
Fold the eligible factory and constructor visits without resetting
the global getter count. The only modeled code that can alter it is
the shadow getter. The direct typed path is independent of all hooks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetSlots
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
open TypedSetTables (recode writeOne active)
open TypedSetStore (State Hooks Edits Concrete Representative)
open TypedArrays.Transfer (raw_step)
open TypedArrayFamily (parentNode holderNode)
open Properties (Applied Fields)
open TypedCallbackLength (ownBase)

def Program.options (p : Program) (flags : Features) :=
  if p.mutable then factories .mutable flags else flags.direct

inductive All (p : Program) (half : Bool) : List Factory → Nat → Prop
  | done : All p half [] 0
  | next : Visits (Visit p · f) (p.k.elements half) →
      All p half fs n → All p half (f::fs) n

structure Passed (p : Program) : Prop where
  config : admissible p = true
  success : ∀ (flags : Features) (half : Bool), All p half (p.options flags) p.total

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  have config := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  refine ⟨config,fun flags half => ?_⟩
  rw [(of_decide_eq_true config).2.1]
  have run : ∀ fs : List Factory, (∀ f ∈ fs, f ∈ factories .mutable flags) → All p half fs 0 := by
    intro fs allowed
    induction fs with
    | nil => exact .done
    | cons f fs ih =>
      refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun g hit => allowed g (.tail _ hit))
      exact fun e seen => visit ok seen (allowed f (.head _))
  refine run _ (fun f seen => ?_)
  unfold Program.options at seen
  split at seen
  · exact seen
  rw [flags.only_passthrough] at seen
  cases seen with
  | head => exact .head _
  | tail _ bad => cases bad

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetSlots
