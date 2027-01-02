import FlowTypedSetEffectsFile
import Test262TypedSetLate

/-! Keep the late-detachment helper separate from ordinary set calls. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedSetLateComposition
open TypedSetLate
open TypedSetEffectsComposition (Checked checked_iff)
variable {p : TypedSetLate.Program}

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked true p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedSetLate.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedSetLate.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedSetLateComposition
