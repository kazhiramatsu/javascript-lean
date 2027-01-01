import FlowTypedOrdinaryBatch
import Test262TypedArrayOrdinary

/-! Keep the source split and the loader's detachment capability. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayOrdinaryComposition
open TypedArrayOrdinary
open Flow.Linear (Code machine effect sequence fetch continue_eq lookup_eq)
open Objects (Key ObjectId)
open Values (Text)

def Pass (detach : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayResizeScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ p.detach = detach ∧ Verified p

theorem pass_iff {detach strict : Bool} {effective : String} :
    Pass detach strict effective ↔ TypedArrayOrdinary.Pass detach strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,m,x⟩ => ⟨a,b,ts,p,l,r,m,verified_iff.mp x⟩,
    fun ⟨a,b,ts,p,l,r,m,x⟩ => ⟨a,b,ts,p,l,r,m,verified_iff.mpr x⟩⟩

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : TypedArrayOrdinary.Program} {detach : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : TypedArrayResizeScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (uses : program.detach = detach) (ok : check program = true)
    (strict : Bool) : Pass detach strict (script strict src) :=
  pass_iff.mpr (TypedArrayOrdinary.pass_cut bind comment tokens parsed uses ok strict)

end JsProof.Test262.TypedArrayOrdinaryComposition
