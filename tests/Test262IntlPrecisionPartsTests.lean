import Test262IntlPrecisionParts

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 3300000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlPrecisionParts.Tests
open Objects.Intl.PrecisionParts
open Objects.Intl.Options (ascii)
open Objects.Intl.Sign (part)

def row (x : String) (y : List (String × String)) : Trial :=
  ⟨⟨false,ascii x⟩,y.map fun item => part item.1 (ascii item.2)⟩
def integer (x y : String) := row x [("integer",y)]
def frac (x y z : String) := row x [("integer",y),("decimal","."),("fraction",z)]

def columns : Program := ⟨false,[
  (.three,[
    row "99999.96" [("integer","100"),("group",","),("integer","000")],
    row "9999999.99" [("integer","10"),("group",","),("integer","000"),("group",","),("integer","000")],
    integer "321.4" "321",frac "11.14" "11" "1",integer "19.97" "20"]),
  (.fixed,[frac "0.9997" "1" "00",frac "2.444" "2" "44",frac "19.98" "20" "0"]),
  (.one,[integer "849" "800",row "982" [("integer","1"),("group",","),("integer","000")],frac "0.00067" "0" "0007",
    integer "18" "20",frac "0.00972" "0" "01"])]⟩

example : verify true columns = true := by kernel_rfl
example : Passed true columns := verified (by kernel_rfl)

def percentage : Program := ⟨true,[
  (.percent,[row "3.141" [("integer","314"),("percentSign","%")]]),
  (.unit,[row "3.141" [("integer","3"),("decimal","."),("fraction","141"),("unit","%")]])]⟩

example : verify false percentage = true := by kernel_rfl
example : verify true percentage = false := by kernel_rfl
example : trial .fixed (frac "19.98" "20" "00") = false := by kernel_rfl
example : trial .unit (row "1" [("integer","100"),("unit","%")]) = false := by kernel_rfl
example : trial .percent (row "1" [("integer","100"),("unit","%")]) = false := by kernel_rfl
example : trial .three (integer "99999.96" "100000") = false := by kernel_rfl

def single (s : String) := match lexAll s with
  | .ok ts =>
    match comparison false .fixed ts with
    | some (x,[]) => trial .fixed x
    | _ => false
  | _ => false

example : single "assert.deepEqual(nfMin.formatToParts(543.05), [{type:'integer',value:'543'},], 'a');" =
    true := by kernel_rfl
example : single "assert.deepEqual(nfOne.formatToParts(543.05), [{type:'integer',value:'543'},], 'a');" =
    false := by kernel_rfl

end JsProof.Test262.IntlPrecisionParts.Tests

#print axioms JsProof.Test262.IntlPrecisionParts.passBoth
#print axioms JsProof.Test262.IntlPrecisionParts.verified
