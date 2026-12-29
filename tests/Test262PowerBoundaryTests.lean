import Test262PowerBoundary
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.PowerBoundary.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def probe (s t repeated : String) (gap := " ") :=
  "if(" ++ s ++ "!==" ++ t ++ "){throw" ++ gap ++
    "new Test262Error('computed: '+(" ++ repeated ++ "));}"

def large := "(1*(Math.pow(2,52))*(Math.pow(2,971)))"
def over := "(1*(Math.pow(2,53))*(Math.pow(2,971)))"
def below := "(-1*(Math.pow(2,53))*(Math.pow(2,971)))"
def biggest := "(1*((Math.pow(2,53))-1)*(Math.pow(2,971)))"

def recognized (s : String) :=
  match lex s with
  | .error _ => false
  | .ok ts => (parse ts).isSome

theorem positive : test (probe over "Infinity" over) = true := by kernel_rfl
theorem negative : test (probe below "-Infinity" below) = true := by kernel_rfl
theorem finite : test (probe large "8.98846567431158e307" large) = true := by kernel_rfl
theorem largest :
    test (probe biggest "1.7976931348623157e308" biggest ++ probe over "Infinity" over) =
      true := by kernel_rfl
theorem powerFree :
    test (probe "1e+308*2" "Infinity" "1e+308*2") = false := by kernel_rfl
theorem wrongSign :
    test (probe "-1e+308*3" "Infinity" "-1e+308*3" ++ probe over "Infinity" over) =
      false := by kernel_rfl
theorem mixed : recognized (probe over "Infinity" below) = false := by kernel_rfl
theorem noThrow : recognized (probe over "Infinity" over "\n") = false := by kernel_rfl
theorem misplaced : recognized (probe over "Infinity" over ++ "x()") = false := by kernel_rfl
theorem exponent :
    recognized (probe "(1*(Math.pow(2,52))*(Math.pow(2,970)))" "Infinity" over) =
      false := by kernel_rfl
theorem unbalanced :
    recognized (probe "(1*(Math.pow(2,52))*(Math.pow(2,971))" "Infinity" over) =
      false := by kernel_rfl

theorem smallerRendering : NumberText.render lowerValue =
    some (GeneratorMeta.ascii "8.988465674311579e+307") := by kernel_rfl
theorem greatestRendering : NumberText.render Decimal.maxValue =
    some (GeneratorMeta.ascii "1.7976931348623157e+308") := by kernel_rfl
theorem smallestRendering : NumberText.render Decimal.maxValue.negate =
    some (GeneratorMeta.ascii "-1.7976931348623157e+308") := by kernel_rfl

def calls (a : Answer) (s : String) : Option (List Exponent) := do
  let .ok ts := lex s | none
  let p ← parse ts
  pure (← execute a p).calls

theorem repeated : calls adjacent (probe large "8.98846567431158e307" large ++
    probe over "Infinity" over) = some [.low,.scale,.low,.scale] := by kernel_rfl
theorem idealOrder : calls ideal (probe large "8.98846567431158e307" large ++
    probe over "Infinity" over) = some [.low,.scale,.high,.scale] := by kernel_rfl


end JsProof.Test262.PowerBoundary.Tests

#print axioms JsProof.Test262.PowerBoundary.Exponent
#print axioms JsProof.Test262.PowerBoundary.Exponent.n
#print axioms JsProof.Test262.PowerBoundary.Answer
#print axioms JsProof.Test262.PowerBoundary.ideal
#print axioms JsProof.Test262.PowerBoundary.below
#print axioms JsProof.Test262.PowerBoundary.adjacent
#print axioms JsProof.Test262.PowerBoundary.branch
#print axioms JsProof.Test262.PowerBoundary.power_value
#print axioms JsProof.Test262.PowerBoundary.previous
#print axioms JsProof.Test262.PowerBoundary.distinct
#print axioms JsProof.Test262.PowerBoundary.Nearby
#print axioms JsProof.Test262.PowerBoundary.exact_choice
#print axioms JsProof.Test262.PowerBoundary.near_choice
#print axioms JsProof.Test262.PowerBoundary.Nearby.cases
#print axioms JsProof.Test262.PowerBoundary.Nearby.within_one
#print axioms JsProof.Test262.PowerBoundary.huge
#print axioms JsProof.Test262.PowerBoundary.literal
#print axioms JsProof.Test262.PowerBoundary.positive_overflow
#print axioms JsProof.Test262.PowerBoundary.negative_overflow
#print axioms JsProof.Test262.PowerBoundary.signed
#print axioms JsProof.Test262.PowerBoundary.Form
#print axioms JsProof.Test262.PowerBoundary.Form.calls
#print axioms JsProof.Test262.PowerBoundary.left
#print axioms JsProof.Test262.PowerBoundary.value
#print axioms JsProof.Test262.PowerBoundary.agreed
#print axioms JsProof.Test262.PowerBoundary.largeValue
#print axioms JsProof.Test262.PowerBoundary.lowerValue
#print axioms JsProof.Test262.PowerBoundary.lower_adjacent
#print axioms JsProof.Test262.PowerBoundary.largest
#print axioms JsProof.Test262.PowerBoundary.ideal_large
#print axioms JsProof.Test262.PowerBoundary.ideal_overflow
#print axioms JsProof.Test262.PowerBoundary.nearby_large
#print axioms JsProof.Test262.PowerBoundary.nearby_finite
#print axioms JsProof.Test262.PowerBoundary.changed_large
#print axioms JsProof.Test262.PowerBoundary.changed_overflow
#print axioms JsProof.Test262.PowerBoundary.plain
#print axioms JsProof.Test262.PowerBoundary.Expected
#print axioms JsProof.Test262.PowerBoundary.expected
#print axioms JsProof.Test262.PowerBoundary.Denotes
#print axioms JsProof.Test262.PowerBoundary.expected_iff
#print axioms JsProof.Test262.PowerBoundary.Probe
#print axioms JsProof.Test262.PowerBoundary.Program
#print axioms JsProof.Test262.PowerBoundary.Fault
#print axioms JsProof.Test262.PowerBoundary.Result
#print axioms JsProof.Test262.PowerBoundary.prepend
#print axioms JsProof.Test262.PowerBoundary.thrown
#print axioms JsProof.Test262.PowerBoundary.execute
#print axioms JsProof.Test262.PowerBoundary.Trace
#print axioms JsProof.Test262.PowerBoundary.execute_iff
#print axioms JsProof.Test262.PowerBoundary.Trace.unique
#print axioms JsProof.Test262.PowerBoundary.Trace.congr
#print axioms JsProof.Test262.PowerBoundary.Trace.offender
#print axioms JsProof.Test262.PowerBoundary.Tokens
#print axioms JsProof.Test262.PowerBoundary.lex
#print axioms JsProof.Test262.PowerBoundary.Parser.sign
#print axioms JsProof.Test262.PowerBoundary.Parser.power
#print axioms JsProof.Test262.PowerBoundary.Parser.first
#print axioms JsProof.Test262.PowerBoundary.Parser.expression
#print axioms JsProof.Test262.PowerBoundary.Parser.right
#print axioms JsProof.Test262.PowerBoundary.Parser.statement
#print axioms JsProof.Test262.PowerBoundary.Parser.program
#print axioms JsProof.Test262.PowerBoundary.parse
#print axioms JsProof.Test262.PowerBoundary.passes
#print axioms JsProof.Test262.PowerBoundary.fails
#print axioms JsProof.Test262.PowerBoundary.check
#print axioms JsProof.Test262.PowerBoundary.check_iff
#print axioms JsProof.Test262.PowerBoundary.fails.excludes
#print axioms JsProof.Test262.PowerBoundary.characterization
#print axioms JsProof.Test262.PowerBoundary.Findings
#print axioms JsProof.Test262.PowerBoundary.findings
#print axioms JsProof.Test262.PowerBoundary.Diagnostic
#print axioms JsProof.Test262.PowerBoundary.diagnostic_both
#print axioms JsProof.Test262.PowerBoundary.replay
#print axioms JsProof.Test262.PowerBoundary.Tests.positive
#print axioms JsProof.Test262.PowerBoundary.Tests.negative
#print axioms JsProof.Test262.PowerBoundary.Tests.finite
#print axioms JsProof.Test262.PowerBoundary.Tests.largest
#print axioms JsProof.Test262.PowerBoundary.Tests.powerFree
#print axioms JsProof.Test262.PowerBoundary.Tests.wrongSign
#print axioms JsProof.Test262.PowerBoundary.Tests.mixed
#print axioms JsProof.Test262.PowerBoundary.Tests.noThrow
#print axioms JsProof.Test262.PowerBoundary.Tests.misplaced
#print axioms JsProof.Test262.PowerBoundary.Tests.exponent
#print axioms JsProof.Test262.PowerBoundary.Tests.unbalanced
#print axioms JsProof.Test262.PowerBoundary.Tests.smallerRendering
#print axioms JsProof.Test262.PowerBoundary.Tests.greatestRendering
#print axioms JsProof.Test262.PowerBoundary.Tests.smallestRendering
#print axioms JsProof.Test262.PowerBoundary.Tests.repeated
#print axioms JsProof.Test262.PowerBoundary.Tests.idealOrder
