import Test262GradualUnderflow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.GradualUnderflow.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def input (n power idx mult cmp : String) :=
 "var value=1.0;var floatValues=new Array(" ++ n ++ ");" ++
 "for(var power=0;power<=1075;" ++ power ++ "){floatValues[power]=value;value=value*.5;}" ++
 "if(floatValues[1075]!==0){throw new Test262Error('zero');}" ++
 "if(floatValues[1074]!==5e-324){throw new Test262Error('min'+floatValues[1074]);}" ++
 "for(var index=1074;index>0;" ++ idx ++ "){" ++
 "if(floatValues[index]===0){throw new Test262Error('low'+index+' where');}" ++
 "if(floatValues[index-1]!==(floatValues[index]*" ++ mult ++
 ")){throw new Test262Error('check'+index);}}" ++
 "if(!(1.7976931348623157E308<Infinity)){throw new Test262Error('top');}" ++
 "if(!(2e+308" ++ cmp ++ "+Infinity)){throw new Test262Error('large');}"

def valid (s : String) :=
  match lex s with
  | .error _ => false
  | .ok ts => (parse ts).isSome

def same (s : String) (x : Values.Number) :=
  match numeral ((bytes s).map Char.toNat) with
  | some l => Equal l x
  | none => false

theorem normal :
    test (input "1076" "power++" "index--" "2.0" "===") = true := by kernel_rfl
theorem wrongSize :
    valid (input "1075" "power++" "index--" "2" "===") = false := by kernel_rfl
theorem changedFactor :
    test (input "1076" "power++" "index--" "3" "===") = false := by kernel_rfl
theorem separated :
    valid (input "1076" "power/*\n*/++" "index--" "2" "===") = false := by kernel_rfl
theorem noLine :
    valid (input "1076" "power++" "index\n--" "2" "===") = false := by kernel_rfl
theorem descending :
    valid (input "1076" "power++" "index++" "2" "===") = false := by kernel_rfl
theorem strictCheck :
    valid (input "1076" "power++" "index--" "2" "!==" ) = false := by kernel_rfl
theorem stableSmall : same "4.940656458412465441766e-324" smallest = true := by kernel_rfl
theorem stableLarge : same "1.79769313486231570814527e308" Decimal.maxValue =
    true := by kernel_rfl
theorem above : same "1.79769313486231581e308" .posInfinity = true := by kernel_rfl
theorem below : same "1.79769313486231580e308" .posInfinity = false := by kernel_rfl
theorem tooTiny : same "2.4e-324" smallest = false := by kernel_rfl
theorem aboveHalf : same "2.5e-324" smallest = true := by kernel_rfl
theorem badZero : same "02.5e-324" smallest = false := by kernel_rfl
theorem suffix : same "2.5e-324x" smallest = false := by kernel_rfl
theorem transition : (sample 1022).bits = 0x0010000000000000 := by kernel_rfl
theorem firstSubnormalPower : (sample 1023).bits = 0x0008000000000000 := by kernel_rfl
theorem before : (sample 1073).bits = 2 := by kernel_rfl
theorem unit : (sample 1074).bits = 1 := by kernel_rfl
theorem final : (sample 1075).bits = 0 := by kernel_rfl


end JsProof.Test262.GradualUnderflow.Tests

#print axioms JsProof.Test262.GradualUnderflow.magnitude
#print axioms JsProof.Test262.GradualUnderflow.ulpPower
#print axioms JsProof.Test262.GradualUnderflow.magnitude_valid
#print axioms JsProof.Test262.GradualUnderflow.exact_power
#print axioms JsProof.Test262.GradualUnderflow.not_nan
#print axioms JsProof.Test262.GradualUnderflow.strict_self
#print axioms JsProof.Test262.GradualUnderflow.strict_nonzero
#print axioms JsProof.Test262.GradualUnderflow.signs
#print axioms JsProof.Test262.GradualUnderflow.ratio_iff
#print axioms JsProof.Test262.GradualUnderflow.exact_product
#print axioms JsProof.Test262.GradualUnderflow.half
#print axioms JsProof.Test262.GradualUnderflow.twice
#print axioms JsProof.Test262.GradualUnderflow.smallest
#print axioms JsProof.Test262.GradualUnderflow.half_units
#print axioms JsProof.Test262.GradualUnderflow.two_units
#print axioms JsProof.Test262.GradualUnderflow.forward
#print axioms JsProof.Test262.GradualUnderflow.backward
#print axioms JsProof.Test262.GradualUnderflow.tie
#print axioms JsProof.Test262.GradualUnderflow.even_choice
#print axioms JsProof.Test262.GradualUnderflow.zero
#print axioms JsProof.Test262.GradualUnderflow.sample
#print axioms JsProof.Test262.GradualUnderflow.start
#print axioms JsProof.Test262.GradualUnderflow.at_min
#print axioms JsProof.Test262.GradualUnderflow.at_zero
#print axioms JsProof.Test262.GradualUnderflow.exact
#print axioms JsProof.Test262.GradualUnderflow.nonzero
#print axioms JsProof.Test262.GradualUnderflow.reflexive
#print axioms JsProof.Test262.GradualUnderflow.inverse
#print axioms JsProof.Test262.GradualUnderflow.next
#print axioms JsProof.Test262.GradualUnderflow.adjacent
#print axioms JsProof.Test262.GradualUnderflow.Store
#print axioms JsProof.Test262.GradualUnderflow.boxed
#print axioms JsProof.Test262.GradualUnderflow.base
#print axioms JsProof.Test262.GradualUnderflow.partialArray
#print axioms JsProof.Test262.GradualUnderflow.heap
#print axioms JsProof.Test262.GradualUnderflow.created
#print axioms JsProof.Test262.GradualUnderflow.Filled
#print axioms JsProof.Test262.GradualUnderflow.empty
#print axioms JsProof.Test262.GradualUnderflow.Filled.more
#print axioms JsProof.Test262.GradualUnderflow.filled
#print axioms JsProof.Test262.GradualUnderflow.Reads
#print axioms JsProof.Test262.GradualUnderflow.Filled.read
#print axioms JsProof.Test262.GradualUnderflow.Writes
#print axioms JsProof.Test262.GradualUnderflow.Filled.write
#print axioms JsProof.Test262.GradualUnderflow.Writes.unique
#print axioms JsProof.Test262.GradualUnderflow.Forward
#print axioms JsProof.Test262.GradualUnderflow.Forward.unique
#print axioms JsProof.Test262.GradualUnderflow.fill
#print axioms JsProof.Test262.GradualUnderflow.exit
#print axioms JsProof.Test262.GradualUnderflow.Reverse
#print axioms JsProof.Test262.GradualUnderflow.review
#print axioms JsProof.Test262.GradualUnderflow.terminal
#print axioms JsProof.Test262.GradualUnderflow.ready
#print axioms JsProof.Test262.GradualUnderflow.written
#print axioms JsProof.Test262.GradualUnderflow.verified
#print axioms JsProof.Test262.GradualUnderflow.final_slots
#print axioms JsProof.Test262.GradualUnderflow.Tokens
#print axioms JsProof.Test262.GradualUnderflow.Literal
#print axioms JsProof.Test262.GradualUnderflow.part
#print axioms JsProof.Test262.GradualUnderflow.lex
#print axioms JsProof.Test262.GradualUnderflow.scanned
#print axioms JsProof.Test262.GradualUnderflow.numeral
#print axioms JsProof.Test262.GradualUnderflow.DecimalLiteral
#print axioms JsProof.Test262.GradualUnderflow.numeral_iff
#print axioms JsProof.Test262.GradualUnderflow.constant
#print axioms JsProof.Test262.GradualUnderflow.Equal
#print axioms JsProof.Test262.GradualUnderflow.equal_iff
#print axioms JsProof.Test262.GradualUnderflow.robust
#print axioms JsProof.Test262.GradualUnderflow.Program
#print axioms JsProof.Test262.GradualUnderflow.Parser.forward
#print axioms JsProof.Test262.GradualUnderflow.Parser.message
#print axioms JsProof.Test262.GradualUnderflow.Parser.finish
#print axioms JsProof.Test262.GradualUnderflow.Parser.slots
#print axioms JsProof.Test262.GradualUnderflow.Parser.reverse
#print axioms JsProof.Test262.GradualUnderflow.Parser.limits
#print axioms JsProof.Test262.GradualUnderflow.parse
#print axioms JsProof.Test262.GradualUnderflow.check
#print axioms JsProof.Test262.GradualUnderflow.Inputs
#print axioms JsProof.Test262.GradualUnderflow.inputs_iff
#print axioms JsProof.Test262.GradualUnderflow.Runs
#print axioms JsProof.Test262.GradualUnderflow.check_iff
#print axioms JsProof.Test262.GradualUnderflow.Runs.all_values
#print axioms JsProof.Test262.GradualUnderflow.Runs.all_digits
#print axioms JsProof.Test262.GradualUnderflow.Pass
#print axioms JsProof.Test262.GradualUnderflow.pass_both
#print axioms JsProof.Test262.GradualUnderflow.replay
#print axioms JsProof.Test262.GradualUnderflow.Tests.normal
#print axioms JsProof.Test262.GradualUnderflow.Tests.wrongSize
#print axioms JsProof.Test262.GradualUnderflow.Tests.changedFactor
#print axioms JsProof.Test262.GradualUnderflow.Tests.separated
#print axioms JsProof.Test262.GradualUnderflow.Tests.noLine
#print axioms JsProof.Test262.GradualUnderflow.Tests.descending
#print axioms JsProof.Test262.GradualUnderflow.Tests.strictCheck
#print axioms JsProof.Test262.GradualUnderflow.Tests.stableSmall
#print axioms JsProof.Test262.GradualUnderflow.Tests.stableLarge
#print axioms JsProof.Test262.GradualUnderflow.Tests.above
#print axioms JsProof.Test262.GradualUnderflow.Tests.below
#print axioms JsProof.Test262.GradualUnderflow.Tests.tooTiny
#print axioms JsProof.Test262.GradualUnderflow.Tests.aboveHalf
#print axioms JsProof.Test262.GradualUnderflow.Tests.badZero
#print axioms JsProof.Test262.GradualUnderflow.Tests.suffix
#print axioms JsProof.Test262.GradualUnderflow.Tests.transition
#print axioms JsProof.Test262.GradualUnderflow.Tests.firstSubnormalPower
#print axioms JsProof.Test262.GradualUnderflow.Tests.before
#print axioms JsProof.Test262.GradualUnderflow.Tests.unit
#print axioms JsProof.Test262.GradualUnderflow.Tests.final
