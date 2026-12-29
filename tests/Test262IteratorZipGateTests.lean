import Test262Reflexivity
import Test262IteratorZipGate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IteratorZipGate.Checks
open Objects Values




open Objects.Iteration
def accepted (intrinsic : Bool) (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify intrinsic)
  | _ => false

example : accepted false "assert.sameValue(typeof Iterator.zipKeyed,'object');" = false := by kernel_rfl

example : accepted false "assert.throws(TypeError,()=>{new Iterator.zipKeyed({});});" = true := by kernel_rfl

example : accepted false "assert.throws(TypeError,()=>{new Iterator.zipKeyed([]);});" = false := by kernel_rfl

example : accepted true "var iter=Iterator.zipKeyed({});assert(iter instanceof Iterator);assert.sameValue(Object.getPrototypeOf(iter),getWellKnownIntrinsicObject('%IteratorHelperPrototype%'));" = true := by kernel_rfl

example : accepted false "var iter=Iterator.zipKeyed({});assert(iter instanceof Iterator);assert.sameValue(Object.getPrototypeOf(iter),getWellKnownIntrinsicObject('%IteratorHelperPrototype%'));" = false := by kernel_rfl

example : accepted false "var validModes=['shortest',undefined];var invalidModes=['bogus'];Iterator.zip([],{});for(var mode of validModes){Iterator.zip([],{mode});}for(var mode of invalidModes){assert.throws(TypeError,function(){Iterator.zip([],{mode});});}for(var mode of invalidModes){var options={mode,get padding(){throw new Test262Error();}};assert.throws(TypeError,function(){Iterator.zip([],options);});}for(var mode of validModes){var options={mode:new String(mode)};assert.throws(TypeError,function(){Iterator.zip([],options);});}var badMode={toString(){throw new Test262Error();},valueOf(){throw new Test262Error();},[Symbol.toPrimitive](){throw new Test262Error();}};assert.throws(TypeError,function(){Iterator.zip([],{mode:badMode});});" = true := by kernel_rfl

example : accepted false "var validModes=['shortest',undefined];var invalidModes=['strict'];Iterator.zip([],{});for(var mode of validModes){Iterator.zip([],{mode});}for(var mode of invalidModes){assert.throws(TypeError,function(){Iterator.zip([],{mode});});}for(var mode of invalidModes){var options={mode,get padding(){throw new Test262Error();}};assert.throws(TypeError,function(){Iterator.zip([],options);});}for(var mode of validModes){var options={mode:new String(mode)};assert.throws(TypeError,function(){Iterator.zip([],options);});}var badMode={toString(){throw new Test262Error();},valueOf(){throw new Test262Error();},[Symbol.toPrimitive](){throw new Test262Error();}};assert.throws(TypeError,function(){Iterator.zip([],{mode:badMode});});" = false := by kernel_rfl

example : check false (.invoke .emptyArray (.object (Read.optionMode "longest")
    (.data (.boxed [88]))) .normal) = true := by kernel_rfl

example : check true (.invoke .plain (.object (Read.optionMode "strict") .raises) .normal) =
    true := by kernel_rfl

example : check true (.invoke .plain (.object (Read.optionMode "longest") .raises) .normal) =
    false := by kernel_rfl

example : check false (.invoke (.bare true) .absent .typeError) = true := by kernel_rfl

#print axioms JsProof.Test262.IteratorZipGate.Checks.prototype_obtained
#print axioms JsProof.Test262.IteratorZipGate.Checks.before_options
#print axioms JsProof.Test262.IteratorZipGate.Checks.mode_object
#print axioms JsProof.Objects.Iteration.Zip.ordinary_mode
#print axioms JsProof.Objects.Iteration.Zip.longest_mode
#print axioms JsProof.Test262.IteratorZipGate.passBoth
end JsProof.Test262.IteratorZipGate.Checks
