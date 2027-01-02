import FlowTypedInputBigAnswer
import Test262TypedInputWidth

/-! Direct BigInt64Array and BigUint64Array calls use the same
constructor plan. The requested element kind selects the signed or
unsigned byte decoder. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedInputWidthComposition
open TypedInputWidth
variable {p : TypedInputWidth.Program}

def Checked (p : TypedInputWidth.Program) :=
  ∃ z, TypedInputBigComposition.Derived p.items (.values p.expected) p.kind .passthrough z

theorem checked_iff : Checked p ↔ Passed p :=
  exists_congr fun _ => TypedInputBigComposition.derived_iff

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedInputWidth.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedInputWidth.passBoth bind comment lex read checked mode)

end JsProof.Test262.TypedInputWidthComposition
