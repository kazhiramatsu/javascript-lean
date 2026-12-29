import Test262Reflexivity
import Test262YieldRelation

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.YieldRelation.Checks
open Objects Values



open GeneratorMeta (flag num ascii)

def sample (star : Bool) (x y : Objects.Value) : Program :=
  ⟨star,[⟨star,.hit⟩,⟨star,.miss⟩],
    [⟨.big 14,⟨flag false,flag true,.undef⟩⟩,
     ⟨.flag false,⟨flag false,flag false,x⟩⟩,
     ⟨.text [],⟨flag true,.undef,y⟩⟩]⟩

example : verify (sample true .undef .undef) = true := by kernel_rfl
example : verify (sample true (flag false) .undef) = false := by kernel_rfl
example : verify (sample false (flag false) (.primitive (.text []))) = true := by kernel_rfl
example : verify (sample false .undef .undef) = false := by kernel_rfl

def operand (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (Read.operand ts).isSome
  | _ => false

example : operand "value=yield*'miss' in obj;" = true := by kernel_rfl
example : operand "value=yield/*\n*/ *'miss' in obj;" = false := by kernel_rfl
example : operand "value=yield 'toString' in obj;" = false := by kernel_rfl
example : operand "value=(yield 'hit') in obj;" = false := by kernel_rfl

#print axioms JsProof.Test262.GeneratorPause.resumed_iff
#print axioms JsProof.Test262.GeneratorPause.forwarded
#print axioms JsProof.Test262.GeneratorPause.ignored
#print axioms JsProof.Test262.YieldRelation.unboxed
#print axioms JsProof.Test262.YieldRelation.membership
#print axioms JsProof.Test262.YieldRelation.innerStep
#print axioms JsProof.Test262.YieldRelation.started
#print axioms JsProof.Test262.YieldRelation.finished
#print axioms JsProof.Test262.YieldRelation.first
#print axioms JsProof.Test262.YieldRelation.postponed
#print axioms JsProof.Test262.YieldRelation.delegated
#print axioms JsProof.Test262.YieldRelation.basic
#print axioms JsProof.Test262.YieldRelation.star
#print axioms JsProof.Test262.YieldRelation.mode_irrelevant
#print axioms JsProof.Test262.YieldRelation.Pass
#print axioms JsProof.Test262.YieldRelation.passBoth
end JsProof.Test262.YieldRelation.Checks
