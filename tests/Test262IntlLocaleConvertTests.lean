import Test262IntlLocaleConvert

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleConvert.Tests

example : Passed trials := verified (by kernel_rfl)
example : verify trials.reverse = false := by kernel_rfl
example : verify (trials.drop 1) = false := by kernel_rfl
example : verify [.exoticCall,.exoticCall] = false := by kernel_rfl
example : (finish {} trials).tail.length = 18 := by kernel_rfl
example : (finish {} trials).past.length = 29 := by kernel_rfl
example : (Trial.exoticCall.advance {}).past.head? = some .asserted := by kernel_rfl

def oneSlot (s : String) := ((lexAll s).toOption.bind trial).map Prod.fst
example : oneSlot "toString:undefined,valueOf(){ throw new CustomError(); }" =
  some .missCall := by kernel_rfl
example : oneSlot "toString:undefined,valueOf(){ throw\nnew CustomError(); }" =
  none := by kernel_rfl
example : oneSlot "toString(){return\n{}},valueOf(){throw new CustomError();}" =
  none := by kernel_rfl
example : oneSlot "toString(){return {}},valueOf(){throw new WrongCustomError();}" =
  none := by kernel_rfl
example : oneSlot "[Symbol.toPrimitive](hint){assert.sameValue(hint,'number');throw new CustomError();}" =
  none := by kernel_rfl

end JsProof.Test262.IntlLocaleConvert.Tests

#print axioms JsProof.Test262.IntlLocaleConvert.passBoth
#print axioms JsProof.Test262.IntlLocaleConvert.verified
