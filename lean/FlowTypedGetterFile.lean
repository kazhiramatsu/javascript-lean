import FlowTypedGetterTrials
import FlowTypedGetterReceivers

/-! Preserve the helper's mutable-environment premise and the filtered
factory order for buffer and byteOffset trials. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetterComposition
open TypedGetter
open TypedArrayInstances (Getter initial)
open TypedArrayBrands (Store Observation number string)
open TypedArrayStates (Layout targetId firstId bufferId target)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Family Features)
open Flow.Linear (Code fetch effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {g : Getter} {h t : Store} {e : Element} {f : Factory}
  {n off : Nat} {trial : Trial} {p : TypedGetter.Program}
open TypedTransferPlans (Direct direct_iff)
open TypedRangeComposition (sequence_iff)

def Checked : TypedGetter.Program → Prop
  | .plain g => Receivers g
  | .visits k t => ∀ flags : Features, TypedWindow.Environment flags → ∀ half,
      TypedTransferPlans.Direct (construct t) (fun f e => PropertyReads e f t) (k.elements half)
        (helper flags t.selection)

theorem checked_iff : Checked p ↔ Passed p := by
  cases p with
  | plain => exact receivers_iff
  | visits k t =>
    refine forall_congr' fun flags => forall_congr' fun _ => forall_congr' fun half => ?_
    exact (TypedTransferPlans.direct_iff (ok:=fun f e => TypedGetter.Runs e f t)
      (fun _ _ => visit_iff)).trans sequence_iff.symm

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedGetter.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedGetter.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedGetterComposition
