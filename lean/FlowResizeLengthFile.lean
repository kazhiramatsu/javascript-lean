import FlowResizeLengthPlan

/-! Both helper configurations keep the same lexed source, parsed
program and allocation bounds as the two-mode length proof. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeLength
open TypedRABLength (Tokens lexAll parse verify)
variable {p : TypedRABLength.Program}

def Checked (p : TypedRABLength.Program) :=
  p.initial ≤ p.maximum ∧ p.maximum ≤ 4096 ∧ Apply p.initial p.maximum p.plan

theorem checked_iff : Checked p ↔ TypedRABLength.Passed p :=
  ⟨fun ⟨n,m,h⟩ => ⟨n,m,apply_iff.mp h⟩,fun h => ⟨h.allocated,h.bounded,apply_iff.mpr h.executed⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABLength.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRABLength.passBoth bind comment lex read checked mode)

end JsProof.Test262.ResizeLength
