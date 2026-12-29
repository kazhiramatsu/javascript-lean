import Test262Reflexivity
import Test262YieldOperand

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.YieldOperand.Checks
open Objects Values



open GeneratorMeta (flag num str ascii)

def shadow (x y : Datum) : Program := ⟨.withScope x y,outline x y⟩

example : verifyWith (shadow (.flag true) (.text [])) = true := by kernel_rfl
example : verify (shadow (.flag true) (.text [])) = false := by kernel_rfl
example : verifyWith ⟨.withScope (.big 4) .null,outline .null (.big 4)⟩ = false := by kernel_rfl
example : verify ⟨.getter,[⟨.object spy,flag false,.count (num 1)⟩,
    ⟨.undef,flag true,.count (num 1)⟩]⟩ = false := by kernel_rfl
example : verify ⟨.absent,[⟨.undef,flag true,.error (str "object") (.object root)⟩]⟩ =
    false := by kernel_rfl

def hasGetter (op : String) :=
  match lexAll ("var callCount=0;var iterSpy = Object.defineProperty( {}, Symbol.iterator, {get:function(){callCount" ++ op ++ "0x1;}});function *g(){yield iterSpy;}") with
  | .ok ts => (Read.accessor ts).isSome
  | _ => false

example : hasGetter "+=" = true := by kernel_rfl
example : hasGetter "+/**/=" = false := by kernel_rfl

example : Read.operand "x" [⟨.word "yield",0,false⟩,⟨.word "x",6,true⟩,⟨.semi,7,false⟩] =
    none := by kernel_rfl

#print axioms JsProof.Test262.YieldOperand.accessor
#print axioms JsProof.Test262.YieldOperand.before_pause
#print axioms JsProof.Test262.YieldOperand.unbound
#print axioms JsProof.Test262.YieldOperand.no_get_iterator
#print axioms JsProof.Test262.YieldOperand.caught
#print axioms JsProof.Test262.YieldOperand.around_with
#print axioms JsProof.Test262.YieldOperand.Pass
#print axioms JsProof.Test262.YieldOperand.passBoth
#print axioms JsProof.Test262.YieldOperand.passWith
end JsProof.Test262.YieldOperand.Checks
