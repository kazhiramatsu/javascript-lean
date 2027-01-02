import JModelFreshSealConstruct
import JModelFreshSealConcrete
import JModelSeries
import Test262FreshSeal

/-! One source and one constructor operand determine the public
profile, permission check and heap-interface obligations. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SealedFresh
open Test262.FreshSeal

def Checked (dynamicProfile : Bool) (c : Test262.FreshSeal.Invocation) :=
  c.code = dynamicProfile ∧ Authorized dynamicProfile c ∧ Every (product c)

theorem checked (dynamicProfile : Bool) (c : Test262.FreshSeal.Invocation) :
    Verified dynamicProfile c ↔ Checked dynamicProfile c := by
  constructor
  · rintro ⟨mode,p,made,all⟩
    obtain ⟨ok,rfl⟩ := creates.mp made
    exact ⟨mode,ok,every.mp all⟩
  · rintro ⟨mode,ok,all⟩
    exact ⟨mode,_,creates.mpr ⟨ok,rfl⟩,every.mpr all⟩

theorem file {W Q R : Type} {sys : Flow.System W Q R} {start : W}
    {src : String} {dynamicProfile strict : Bool} :
    Pass dynamicProfile strict src ↔
      Accepted sys start lexAll parse strict src (Checked dynamicProfile) :=
  Series.file (checked dynamicProfile)

end JsProof.JSCert.Registered.SealedFresh
