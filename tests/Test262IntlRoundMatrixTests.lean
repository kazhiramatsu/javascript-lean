import Test262IntlRoundMatrix

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlRoundMatrix.Tests
open Objects.Intl.Options (ascii)
open Objects.Intl.Digits.Access (peek)

def opts : IntlDecimalRound.Bag :=
  [("minimumSignificantDigits",.number 2),("minimumFractionDigits",.number 1)]

def xs := [(ascii "1.3",ascii "1.3")]
def row : Row := ⟨ascii "digits",opts,xs,xs,xs⟩

example : verify [row] = true := by kernel_rfl
example : verify [row,row] = false := by kernel_rfl
example : verify [{row with auto:=[]}] = false := by kernel_rfl
example : verify [{row with less:=[(ascii "1.3",ascii "1.8")]}] = false := by kernel_rfl
example : peek (result opts .more) "userGrouping" = .primitive (.flag false) :=
  ((spread (xs:=opts) (by kernel_rfl)).ignored .more).1
example : peek (result opts .less) "useGrouping" = .undef :=
  ((spread (xs:=opts) (by kernel_rfl)).ignored .less).2.1
example : align [(ascii "a",opts)] [(ascii "a",xs)] [(ascii "x",xs)] [(ascii "a",xs)] = none :=
  by kernel_rfl

#print axioms JsProof.Test262.IntlRoundMatrix.spread
#print axioms JsProof.Test262.IntlRoundMatrix.enumerated
#print axioms JsProof.Test262.IntlRoundMatrix.passBoth
end JsProof.Test262.IntlRoundMatrix.Tests
