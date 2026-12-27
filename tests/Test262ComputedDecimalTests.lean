import Test262ComputedDecimalFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.DecimalKeys
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.DecimalKeys.lexAll
#print axioms JsProof.Test262.Classes.DecimalKeys.Fixed.value
#print axioms JsProof.Test262.Classes.DecimalKeys.Fixed.key
#print axioms JsProof.Test262.Classes.DecimalKeys.place
#print axioms JsProof.Test262.Classes.DecimalKeys.lower
#print axioms JsProof.Test262.Classes.DecimalKeys.parse
#print axioms JsProof.Test262.Classes.DecimalKeys.Pass
#print axioms JsProof.Test262.Classes.DecimalKeys.splitBind
#print axioms JsProof.Test262.Classes.DecimalKeys.Fixed.denotes
#print axioms JsProof.Test262.Classes.DecimalKeys.Fixed.Denotes.unique
#print axioms JsProof.Test262.Classes.DecimalKeys.Fixed.Denotes.keyOf
#print axioms JsProof.Test262.Classes.DecimalKeys.compiled
#print axioms JsProof.Test262.Classes.DecimalKeys.parsed
#print axioms JsProof.Test262.Classes.DecimalKeys.pass
#print axioms JsProof.Test262.Classes.DecimalKeys.Compiled.length
#print axioms JsProof.Test262.Classes.DecimalKeys.Compiled.at_decimal
#print axioms JsProof.Test262.Classes.DecimalKeys.Fixed.rendered
#print axioms JsProof.Test262.Classes.DecimalKeys.same_number
#print axioms JsProof.Test262.Classes.DecimalKeys.same_text

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "class Q{[.25]=17;}let q=new Q();assert.sameValue(q[.25],17);" = true := by kernel_rfl
example : accepted "let o={[.25]:17};assert.sameValue(o[.25],17);" = true := by kernel_rfl
example : accepted "class Q{static [.25](){return 17;}}assert.sameValue(Q[.25](),17);" = true := by kernel_rfl
example : accepted "var Q=class{get .25(){return 17;}};assert.sameValue(Q.prototype[.25],17);" = true := by kernel_rfl
example : accepted "let Q=class{[.25]=()=>{return 17;};}; let q=new Q();assert.sameValue(q[.25](),17);" = true := by kernel_rfl
example : accepted "class Q{[0.0000001]=17;}let q=new Q();assert.sameValue(q[\"1e-7\"],17);" = true := by kernel_rfl
example : accepted "class Q{[0.000001]=17;}let q=new Q();assert.sameValue(q[\"0.000001\"],17);" = true := by kernel_rfl
example : accepted "var Q=class{get 0.10000000000000001(){return 17;}};assert.sameValue(Q.prototype[\"0.1\"],17);" = true := by kernel_rfl
example : accepted "class Q{[0.1250]=17;}let q=new Q();assert.sameValue(q[String(.125)],17);" = true := by kernel_rfl
example : accepted "class Q{[9007199254740993.0]=17;}let q=new Q();assert.sameValue(q[\"9007199254740992\"],17);" = true := by kernel_rfl
example : accepted "class Q{[.0]=17;}let q=new Q();assert.sameValue(q[\"0\"],17);" = true := by kernel_rfl
example : accepted "let o={[.1]:1,[0.10000000000000001]:2};assert.sameValue(o[.1],2);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "class Q{[0.0000001]=17;}let q=new Q();assert.sameValue(q[\"0.0000001\"],17);" = false := by kernel_rfl
example : accepted "class Q{[.2]=17;}let q=new Q();assert.sameValue(q[\".2\"],17);" = false := by kernel_rfl
example : accepted "class Q{[.2]=17;}let q=new Q();assert.sameValue(q[.3],17);" = false := by kernel_rfl
example : accepted "class Q{[0.10000000000000001]=17;}let q=new Q();assert.sameValue(q[\"0.10000000000000001\"],17);" = false := by kernel_rfl
example : accepted "class Q{[.25]=17;}let q=new Q();assert.sameValue(q[.25],18);" = false := by kernel_rfl
example : accepted "class Q{static [.25](){return 17;}}assert.sameValue(Q[.25](),1);" = false := by kernel_rfl
example : accepted "let o={[.1]:1,[0.10000000000000001]:2};assert.sameValue(o[.1],1);" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "class Q{[. 25]=17;}let q=new Q();assert.sameValue(q[.25],17);" = false := by kernel_rfl
example : accepted "class Q{[.2.5]=17;}let q=new Q();assert.sameValue(q[.25],17);" = false := by kernel_rfl
example : accepted "let o={[01.5]:17};assert.sameValue(o[.25],17);" = false := by kernel_rfl
example : accepted "let o={[.2n]:17};assert.sameValue(o[.25],17);" = false := by kernel_rfl
example : accepted "class Q{static [3.2foo](){return 17;}}assert.sameValue(Q[.25](),17);" = false := by kernel_rfl
example : accepted "let Q=class{[.25]=()\n=>{return 17;};}; let q=new Q();assert.sameValue(q[.25](),17);" = false := by kernel_rfl
example : accepted "class Q{[.25]=17;}let q=new Q();assert.sameValue(q[.25],17);@bad" = false := by kernel_rfl
example : accepted "class Q{[.]=17;}let q=new Q();assert.sameValue(q[.25],17);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "class Q{[.25 + 0]=17;}let q=new Q();assert.sameValue(q[.25],17);" = false := by kernel_rfl
example : accepted "class Q{static [.25](){return\n17;}}assert.sameValue(Q[.25](),17);" = false := by kernel_rfl
example : accepted "class Q{[.25]=.25;}let q=new Q();assert.sameValue(q[.25],17);" = false := by kernel_rfl
example : accepted "class Q{[.25]=17;}let q=new Q();assert.sameValue(q[.25],.25);" = false := by kernel_rfl
example : accepted "let o={a:1};assert.sameValue(o['a'],1);" = false := by kernel_rfl
example : accepted "let o={[1.25e0]:17};assert.sameValue(o[.25],17);" = false := by kernel_rfl
example : accepted "let Q=class{[.25/*comment*/]=()=>{return 17;};}; let q=new Q();assert.sameValue(q[.25](),17);" = false := by kernel_rfl
example : accepted "class Q{[1_0.2]=17;}let q=new Q();assert.sameValue(q[.25],17);" = false := by kernel_rfl
example : accepted "class Q{[1.]=17;}let q=new Q();assert.sameValue(q[.25],17);" = false := by kernel_rfl
example : accepted "var Q=class{get [(1.25)](){return 17;}};assert.sameValue(Q.prototype[.25],17);" = false := by kernel_rfl
example : accepted "class Q{[0.123456789012345678901]=17;}let q=new Q();assert.sameValue(q[.25],17);" = false := by kernel_rfl
example : accepted "var Q=class{get .25/*a*/(){return 17;}};assert.sameValue(Q.prototype[.25],17);" = false := by kernel_rfl
example : accepted "class Q{[.25]=17;}let q=new Q();assert.sameValue(q[String(.25 + 0)],17);" = false := by kernel_rfl
example : accepted "let o={[.1]:.5};assert.sameValue(o[.1],.5);" = false := by kernel_rfl

end Tests
end JsProof.Test262.Classes.DecimalKeys
