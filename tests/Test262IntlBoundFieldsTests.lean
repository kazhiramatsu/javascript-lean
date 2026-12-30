import Test262Reflexivity
import Test262IntlBoundFields

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlBoundFields.Checks
open Objects Values
open GeneratorMeta (ascii)

example : verify .plain (.back .collator .collator) = true := by kernel_rfl
example : verify .plain (.back .collator .number) = false := by kernel_rfl
example : verify .plain (.cache .date) = true := by kernel_rfl
example : verify .property (.cache .date) = false := by kernel_rfl
example : verify .property (.inspect .date (.name [])) = true := by kernel_rfl
example : verify .property (.inspect .date (.name (ascii "format"))) = false := by kernel_rfl
example : verify .property (.inspect .number (.length 2)) = false := by kernel_rfl
example : verify .property (.inspect .collator (.length 2)) = true := by kernel_rfl
example : verify .array (.inspect .date (.order (ascii "name") (ascii "length"))) = false :=
  by kernel_rfl
example : verify .array (.inspect .date (.order (ascii "length") (ascii "name"))) = true :=
  by kernel_rfl

def test (source : String) (mode : Profile) : Bool := Id.run do
  let .ok ts := lexAll source | return false
  let some p := parse ts | return false
  return verify mode p

def exampleLength (s : String) :=
  "var formatFn=new Intl.NumberFormat().format;verifyProperty(formatFn,'length'," ++
    "{value:" ++ s ++ ",writable:false,enumerable:false,configurable:true});"

example : test (exampleLength "1") .property = true := by kernel_rfl
example : test (exampleLength "3") .property = false := by kernel_rfl
example : test (exampleLength "1" ++ "throw 0;") .property = false := by kernel_rfl
example : test "assert.sameValue(Intl.Collator.prototype.constructor,Intl.DateTimeFormat);" .plain = false :=
  by kernel_rfl
example : test "var formatFn=new Intl.Collator().compare;assert.compareArray(Object.getOwnPropertyNames(formatFn),['length','name']);" .array = false :=
  by kernel_rfl

#print axioms JsProof.Objects.Intl.BoundFields.independent
#print axioms JsProof.Test262.IntlBoundFields.paired
#print axioms JsProof.Test262.IntlBoundFields.passBoth
end JsProof.Test262.IntlBoundFields.Checks
