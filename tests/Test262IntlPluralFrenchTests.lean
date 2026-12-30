import Test262IntlPluralFrench

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralFrench.Tests
open Values Objects
open Intl.PluralFrench
open Intl.Options (ascii)

example : label false .mixed ≠ label true .mixed := by decide
example : (output false .micro).code = ascii "0" := by kernel_rfl
example : (output true .micro).code = ascii "0.000001" := by kernel_rfl
example : (output true .mixed).code = (output false .mixed).code := by kernel_rfl
example : Row.matches ⟨.mixed,ascii "many",ascii "other"⟩ = false := by kernel_rfl
example : verify [] = false := by kernel_rfl
example : parse [⟨.word "const",false⟩] = none := by kernel_rfl
example : Passed (terms.map (fun x => ⟨x,label false x,label true x⟩)) := verified (by kernel_rfl)
example : verify (terms.reverse.map (fun x => ⟨x,label false x,label true x⟩)) = false := by kernel_rfl

def mini (x : String) := "{value:" ++ x ++ ",standard:'other',compact:'many',},"
def reads (x : String) := ((lexAll (mini x)).toOption.bind (rows [.mixed])).isSome
example : reads "1.5e6" = true := by kernel_rfl
example : reads "1.5e60" = false := by kernel_rfl
example : reads "1.5e6n" = false := by kernel_rfl
example : reads "1.5e6+1" = false := by kernel_rfl
example : reads "1.5e-6" = false := by kernel_rfl

end JsProof.Test262.IntlPluralFrench.Tests

#print axioms JsProof.Test262.IntlPluralFrench.passBoth
#print axioms JsProof.Test262.IntlPluralFrench.verified
