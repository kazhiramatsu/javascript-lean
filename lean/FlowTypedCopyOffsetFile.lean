import FlowTypedCopyOffsetRun
import FlowTypedTransferBatch
import FlowTypedArrayVisitsChecks

/-! Preserve mutable-factory order, feature switches and all constructor
visits. The source certificate includes the ordinary lexer and parser. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCopyOffsetComposition
open TypedCopyOffset (base aliasView second arguments size heap receiver)
open TypedArrayStates (targetId bufferId)
open TypedArrayFamily (Factory Family Features Visits)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.ArrayRange (Copy)
open TypedStaticStore (record)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {n : Nat} {p : TypedCopyOffset.Program} {e : Element} {f : Factory} {c : Copy}
  {le : Bool} {h t : Bytes}
open TypedCopyOffset (Tokens lexAll parse verify)
open TypedArraySetup (factories)
open TypedArrayVisits (Across across_iff)

def Checked (p : TypedCopyOffset.Program) :=
  ∀ flags : Features, ∀ half,
    Across (Executed p) select (Family.numeric.elements half) (factories .mutable flags)

theorem checked_iff : Checked p ↔ TypedCopyOffset.Passed p := by
  apply forall_congr'
  intro flags
  apply forall_congr'
  intro half
  rw [across_iff (fun _ _ => selected_iff)]
  exact (TypedTransferPlans.each (all:=TypedSpan.Every _) True.intro
    (fun _ _ => Iff.rfl) _).symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCopyOffset.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedCopyOffset.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedCopyOffsetComposition
