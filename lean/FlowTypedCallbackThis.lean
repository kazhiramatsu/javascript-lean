import FlowTypedCallbackFile
import Test262TypedCallbackThis

/-! The source selects its single mode. The same machine binds each
missing, undefined or explicit argument at callback entry. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedCallbackThisComposition
open TypedCallbackThis
open TypedCallbackComposition (Passed passed_iff)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    p.strict = strict ∧ Passed p.task strict

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedCallbackThis.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,m,x⟩ => ⟨ts,p,l,r,m,passed_iff.mp x⟩,
    fun ⟨ts,p,l,r,m,x⟩ => ⟨ts,p,l,r,m,passed_iff.mpr x⟩⟩

theorem passOne {raw header body : String} {ts : TypedCallbackThis.Tokens}
    {p : TypedCallbackThis.Program} {mode : Bool}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : verify mode p = true) : Pass mode (script mode raw) :=
  pass_iff.mpr (TypedCallbackThis.passOne bind comment lex parsed ok)

end JsProof.Test262.TypedCallbackThisComposition
