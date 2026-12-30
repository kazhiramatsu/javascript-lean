import Test262Reflexivity
import Test262IntlCanonicalPower

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlCanonicalPower.Checks
open Objects Values



open Intl.Options (ascii)

example : Findings ⟨ascii "th-th",ascii "not_a_locale",ascii "th-TH"⟩ :=
  verified (by kernel_rfl)
example : verify ⟨ascii "TH-th",ascii "fr",ascii "th-th"⟩ = false := by kernel_rfl
example : Power.Successful .nan := (Power.successful_iff _).mpr special.1
example : ¬ Power.Successful .posZero := Power.not_safe
example : Power.Thrown (.ofNat 1) := Power.thrown (by rw [control.2]; decide)

def same (s : String) :=
  match lexAll s with
  | .ok ts => (Read.sameLine ts [.tenths 1 3]).isSome
  | _ => false

example : same " 1.3" = true := by kernel_rfl
example : same " 1 . 3" = false := by kernel_rfl
example : same "/*\n*/1.3" = false := by kernel_rfl

def accepts (gap : String) :=
  let code := "var count=0;var locs={get length(){if(count" ++ gap ++
    "++>0)throw 42;return 0;}};var locales=Intl.getCanonicalLocales(locs);" ++
    "assert.sameValue(locales.length,0);"
  match lexAll code with
  | .ok ts => (Read.count ts).isSome
  | _ => false

example : accepts " " = true := by kernel_rfl
example : accepts "\n" = false := by kernel_rfl
example : accepts "/*\n*/" = false := by kernel_rfl
#print axioms JsProof.Test262.IntlCanonicalPower.passBoth
end JsProof.Test262.IntlCanonicalPower.Checks
