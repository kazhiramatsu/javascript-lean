import ObjectTemporalCivilYear
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Objects.Temporal.Civil.QingTests

theorem expanded :
    Qing.compute 1899 = some (-25892,⟨[30,29,30,30,29,30,29,30,29,30,29,30],none,-25537⟩) :=
  by kernel_rfl
theorem start : (Date.mk 1899 2 10).epochDays = prior.start := by kernel_rfl
theorem finish : (Date.mk 1900 1 31).epochDays = prior.start + (prior.widths.sum : Int) :=
  by kernel_rfl
theorem below : System.chinese.plan 1898 = none ∧ System.dangi.plan 1898 = none := ⟨rfl,rfl⟩
theorem ordinary : Qing.repeatTerm (Qing.beginYear 1899) = false := by kernel_rfl

end JsProof.Objects.Temporal.Civil.QingTests

#print axioms JsProof.Objects.Temporal.Qing.brackets
#print axioms JsProof.Objects.Temporal.Civil.prior_derived
#print axioms JsProof.Objects.Temporal.Civil.prior_boundary
#print axioms JsProof.Objects.Temporal.Civil.QingTests.expanded
