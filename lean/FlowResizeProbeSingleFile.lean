import FlowResizeProbeSingle

/-! Direct Int8 invocations and helper-driven numeric constructors
share the same observation. Preserve the helper and factory conditions. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.ResizeProbe.Single
open TypedRABProbe (Tokens lexAll)
open TypedRABProbe.Single (parse verify)
open TypedArrayFamily (Family Features Visits visits_iff)
variable {p : TypedRABProbe.Single.Program}

def Checked (p : TypedRABProbe.Single.Program) :=
  if p.helper then ∀ flags : Features, ∀ enabled le,
    flags.direct = [.passthrough] ∧ Visits (Complete p le) (Family.numeric.elements enabled)
  else ∀ le, Complete p le .int8

theorem checked_iff : Checked p ↔ TypedRABProbe.Single.Passed p := by
  rw [Checked,TypedRABProbe.Single.Passed]
  cases p.helper with
  | false => exact forall_congr' fun _ => complete_iff
  | true =>
    apply forall_congr'
    intro flags
    exact forall_congr' fun enabled => forall_congr' fun le => and_congr Iff.rfl
      ⟨fun h => visits_iff.mpr fun e m => complete_iff.mp (visits_iff.mp h e m),
       fun h => visits_iff.mpr fun e m => complete_iff.mpr (visits_iff.mp h e m)⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedRABProbe.Single.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedRABProbe.Single.passBoth bind comment lex read checked mode)

end JsProof.Test262.ResizeProbe.Single
