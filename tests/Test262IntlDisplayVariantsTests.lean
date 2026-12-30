import Test262Reflexivity
import Test262IntlDisplayVariants

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDisplayVariants.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.DisplayVariants

def e (s : String) : Entry := ⟨ascii s,ascii s⟩
def variants := [e "abcde",e "fghij",e "6789",e ""]
def sample : Tables := ⟨[e "zz"],[e ""],[e "GB"],variants⟩
def good : Tables := {sample with regions:=[e "gb"]}

-- Four initial calls and two further calls for each nonempty variant.
example : calls good = 10 := by kernel_rfl
example : fields good = true := by kernel_rfl
example : fields sample = false := by kernel_rfl
example : fields {good with entries:=[e "abcde",e "abcde"]} = false := by kernel_rfl
example : fields {good with entries:=[e "abcd"]} = false := by kernel_rfl
example : fields {good with entries:=[e "a-abc"]} = false := by kernel_rfl
example : fields {good with regions:=[e "419"]} = true := by kernel_rfl
example : ((paths variants (e "fghij",1)).map fun vs =>
    Row.code ⟨e "zz",e "",e "gb",vs⟩) =
  ["zz-gb-fghij","zz-gb-fghij-abcde","zz-gb-fghij-abcde-6789"].map ascii := by kernel_rfl

def filterCheck (body : String) : Bool :=
  match lexAll body with
  | .ok tokens => (Read.callback tokens).isSome
  | _ => false
example : filterCheck "function notEmpty(subtag){return subtag!=='';}" = true := by kernel_rfl
example : filterCheck "function notEmpty(subtag){return\nsubtag!=='';}" = false := by kernel_rfl
example : filterCheck "function notEmpty(subtag){return/*\n*/subtag!=='';}" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlDisplayVariants.passBoth
#print axioms JsProof.Objects.Intl.DisplayVariants.Prepared.accepted
#print axioms JsProof.Objects.Intl.DisplayVariants.counted
end JsProof.Test262.IntlDisplayVariants.Checks
