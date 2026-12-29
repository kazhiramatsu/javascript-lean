import Test262Reflexivity
import Test262YieldLiteral

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.YieldLiteral.Checks
open Objects Values




def token (s : String) := match lexAll s with
  | .ok ts => ts.length
  | _ => 0

example : token "yield/hat/i" = 2 := by kernel_rfl
example : token "yield/*\n*//hat/i" = 0 := by kernel_rfl
example : Read.template "`0${yield 2}4${5}6`" = none := by kernel_rfl
example : Read.template "`0${yield}4${05}6`" = none := by kernel_rfl

def hasBody (box : Bool) (body : String) : Bool :=
  match lexAll body with
  | .ok ts => (Read.body box ts).any fun p => p.2.isEmpty
  | _ => false

example : hasBody true "function*g(){received=yield/hat/i;complete=false;}iter=g();" =
    true := by kernel_rfl
example : hasBody false "function*g(){str=`0${yield}4${5}6`;complete=false;}iter=g();" =
    true := by kernel_rfl

def regex (subject : Text) (hit : Bool) : Bool := Id.run do
  let some rx := Read.regexp "/hat/i" | return false
  return verify ⟨⟨.regexp rx subject,true,false⟩,[
    .literal (.flag true),.literal .undef,.literal (.flag true),.literal .undef,
    .literal (.flag false),.literal (.flag hit),.sent,.literal (.flag false),
    .literal (.flag true),.literal .undef]⟩

example : regex [72,97,84] true = true := by kernel_rfl
example : regex [72,97,84] false = false := by kernel_rfl

def interpolate (expected : Text) : Bool := Id.run do
  let some f := Read.template "`0${yield}4${ 5 }6`" | return false
  return verify ⟨⟨.template f 3,true,false⟩,[
    .literal (.flag true),.literal .undef,.literal (.flag true),.literal .undef,
    .literal (.flag false),.literal .undef,.literal (.text expected),.literal (.flag false),
    .literal (.flag true),.literal .undef]⟩

example : interpolate [48,51,52,53,54] = true := by kernel_rfl
example : interpolate [48,52,53,54] = false := by kernel_rfl

#print axioms JsProof.Test262.YieldLiteral.Template.interpolated
#print axioms JsProof.Test262.YieldLiteral.created
#print axioms JsProof.Test262.YieldLiteral.tested
#print axioms JsProof.Test262.YieldLiteral.suspended
#print axioms JsProof.Test262.YieldLiteral.assigned
#print axioms JsProof.Test262.YieldLiteral.bypass
#print axioms JsProof.Test262.YieldLiteral.identity
#print axioms JsProof.Test262.YieldLiteral.stepped
#print axioms JsProof.Test262.YieldLiteral.verified
#print axioms JsProof.Test262.YieldLiteral.passBoth
end JsProof.Test262.YieldLiteral.Checks
