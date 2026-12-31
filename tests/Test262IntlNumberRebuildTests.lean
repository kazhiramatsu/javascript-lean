import Test262IntlNumberRebuild

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 3700000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlNumberRebuild.Tests
open Objects.Intl.NumberRebuild
open Objects.Intl.Options (ascii)

def readReducer (x : String) : Bool :=
  match lexAll ("function reduce(parts){return" ++ x ++ ".value).join('');}") with
  | .ok ts => (reducer ts).isSome
  | _ => false

example : readReducer " parts.map(part=>part" = true := by kernel_rfl
example : readReducer "\nparts.map(part=>part" = false := by kernel_rfl
example : readReducer " parts.map(part\n=>part" = false := by kernel_rfl
example : readReducer " parts.map(part=>other" = false := by kernel_rfl

def checkCall (x : String) : Bool :=
  match lexAll (x ++ ");") with
  | .ok ts => ((call ts).map fun p => p.2.length == 1).getD false
  | _ => false

example : checkCall "['de'],{maximumSignificantDigits:3},-700" = true := by kernel_rfl
example : checkCall "['de'],{maximumSignificantDigits:4},-700" = false := by kernel_rfl
example : checkCall "'pl'" = true := by kernel_rfl
example : checkCall "['pl','es']" = false := by kernel_rfl

def synthetic (n : String) : Program :=
  ⟨⟨false,ascii "12345.67"⟩, ⟨false,ascii "0.275"⟩,
  [⟨.polish,.omitted,.missing⟩,⟨.german,.code,.second⟩,⟨.german,.five,.first⟩,
    ⟨.german,.bare,.literal ⟨true,ascii n⟩⟩]⟩

example : Passed (synthetic "35324234235") := verified (by kernel_rfl)
example : verify (synthetic "x1") = false := by kernel_rfl
example : verify {synthetic "0" with calls := []} = false := by kernel_rfl
end JsProof.Test262.IntlNumberRebuild.Tests

#print axioms JsProof.Test262.IntlNumberRebuild.passBoth
#print axioms JsProof.Test262.IntlNumberRebuild.verified
