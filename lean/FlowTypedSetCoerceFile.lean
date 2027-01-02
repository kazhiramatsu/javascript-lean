import FlowTypedSetCoerceObserve
import FlowTypedTransferDirect

/-! Preserve both helper flags and the source-level test statement. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCoerceComposition
open TypedSetCoerce
open TypedArrayFamily (Family Factory Features Visits)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (End)
open TypedSetStore (Representative State)
open TypedSetStoreComposition (Built built_iff)
open TypedCtorNewComposition (expect expect_iff)
open Flow.Linear (Code effect sequence fetch require)
open Flow.TypedTransfer (Execution execution_iff Models)
open GeneratorMeta (V)
open Values (Datum)
open DataViewFlow (Trace)
variable {h t : Mem} {f : Factory} {e : Element} {z : End (State TypedSetCoerce.Trace)}
  {p : TypedSetCoerce.Program}
open TypedTransferPlans (Direct direct_iff)
open TypedArraySetup (factories)

def Checked (p : TypedSetCoerce.Program) :=
  ∀ flags half, Direct (setup p) (Seen p) (p.kind.elements half) (factories .mutable flags)

theorem checked_iff : Checked p ↔ Passed p :=
  ⟨fun ok flags half => (direct_iff (fun _ _ => instance_iff)).mp (ok flags half),
    fun ok flags half => (direct_iff (fun _ _ => instance_iff)).mpr (ok flags half)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetCoerce.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetCoerce.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetCoerceComposition
