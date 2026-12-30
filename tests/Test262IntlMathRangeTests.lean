import Test262IntlMathRange

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlMathRange.Checks
open Objects Values
open Intl.MathRange
open IntlLocaleRange (codec)
open Intl.Options (ascii)

example : amount codec (.number .negZero) = some .negativeZero := by rfl
example : amount codec (.number .posZero) = some (.integer 0) := by kernel_rfl
example : amount codec (.number .posInfinity) = some (.infinity false) := by kernel_rfl
example : amount codec (.number .negInfinity) = some (.infinity true) := by kernel_rfl
example : amount codec (.big 9007199254740993) = some (.integer 9007199254740993) := by rfl
example : amount codec (.text (ascii "-000")) = some .negativeZero := by rfl
example : amount codec (.text (ascii "-Infinity")) = some (.infinity true) := by rfl
example : amount codec (.text (ascii "9.125")) = none := by rfl

def folded (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

def scriptA (x y want : String) :=
  "const nf=new Intl.NumberFormat(); assert.sameValue(typeof nf.formatRange(" ++
  x ++ "," ++ y ++ "), '" ++ want ++ "', 'should return string not throw RangeError');"

example : folded (scriptA "480" "9" "string") = true := by kernel_rfl
example : folded (scriptA "4n" "-0" "string") = true := by kernel_rfl
example : folded (scriptA "Infinity" "0n" "object") = false := by kernel_rfl
example : folded (scriptA "Infinity" "NaN" "string") = false := by kernel_rfl
example : folded (scriptA "03n" "1n" "string") = false := by kernel_rfl
example : folded (scriptA "3.1" "1" "string") = false := by kernel_rfl
example : folded (scriptA "9007199254740993" "1" "string") = false := by kernel_rfl

def wrong : Objects.Value := .primitive (.number .nan)

theorem rejects_nan (h : Heap Unit) (ops : Strings.Ops Unit) (same : ops.codec = codec) :
    ¬ Accepted .text (service .text).slots ops h (service .text).receiver
      wrong (.primitive (.big 1)) .nan (.integer 1) h := by
  have left : Converted ops h wrong (.normal .nan,h) := by
    apply amount_ok (d:=.number .nan)
    rw [same];kernel_rfl
  intro accepted
  have bad := (accepted_iff rfl rfl left (big ops h 1)).mp accepted
  cases bad

#print axioms JsProof.Test262.IntlMathRange.passBoth
#print axioms JsProof.Objects.Intl.MathRange.accepted_iff
#print axioms JsProof.Objects.Intl.MathRange.right_precedes
#print axioms JsProof.Test262.IntlMathRange.Checks.rejects_nan
end JsProof.Test262.IntlMathRange.Checks
