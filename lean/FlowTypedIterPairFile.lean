import FlowTypedIterCoreFile
import Test262TypedIterPair

/-! Pair syntax requires its own reader and compareArray.js. Collection
uses the same entry allocation and closing request as the core plans. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedIterPairComposition
open TypedIterPair
open TypedIterCoreComposition (Checked checked_iff)
variable {p : TypedIterPair.Program}

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedIterPair.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedIterPair.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedIterPairComposition
