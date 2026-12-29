import Test262Reflexivity
import Test262ArrayCoercionStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayCoercion.Checks
open Objects Values



def check (pieces : List String) : Bool :=
  ((pieces.mapM readPiece).bind grouped).any verify

example : check ["var obj={};obj.pop=Array.prototype.pop;",
    "obj[0]=8;obj.length={valueOf(){return 1},toString(){throw 'miss'}};var pop=obj.pop();assert.sameValue(pop,8);"] =
    true := by kernel_rfl
example : check ["var obj={};obj.push=Array.prototype.push;",
    "obj.length={toString(){return 5}}\nvar push=obj.push();assert.sameValue(push,5);"] =
    true := by kernel_rfl
example : check ["var x=new Array(4,7);",
    "var object={valueOf(){return '*'},toString(){return {}}};assert.sameValue(x.join(object),'4*7');"] =
    true := by kernel_rfl
example : check ["var object={valueOf:function(){throw 'bad'}};var x=new Array(object);assert.sameValue(x.join(),'[object Object]');"] =
    true := by kernel_rfl
example : check ["var object={toString(){return 'q'}};var x=new Array(object);assert.sameValue(x.toString(),x.join());"] =
    true := by kernel_rfl
example : check ["var obj={};obj.join=Array.prototype.join;",
    "assert.throws(Test262Error,()=>{obj.length={valueOf(){throw new Test262Error()}};obj.join();});"] =
    true := by kernel_rfl
example : check ["var obj={};obj.join=Array.prototype.join;",
    "assert.throws(TypeError,()=>{obj.length={valueOf(){throw new Test262Error()}};obj.join();});"] =
    false := by kernel_rfl
example : check ["var x=new Array(3,9);",
    "try{var object={toString(){throw 'h'}};[].join(object);throw new Test262Error('missing'+([].join(object)));}catch(e){assert.sameValue(e,'h');}"] =
    true := by kernel_rfl
example : check ["var object={toString(){return\n'bad'}};var x=new Array(object);assert.sameValue(x.join(),'bad');"] =
    false := by kernel_rfl
example : check ["var object={toString(){return 'k'}};var x=new Array(object);assert.sameValue(x.join(),'a');"] =
    false := by kernel_rfl
example : check ["var obj={};obj.shift=Array.prototype.shift;",
    "obj.length={valueOf(){return 2}};var push=obj.push();assert.sameValue(push,2);"] =
    false := by kernel_rfl

#print axioms JsProof.Test262.ArrayCoercion.decimal_agrees
#print axioms JsProof.Test262.ArrayCoercion.offset_iff
#print axioms JsProof.Test262.ArrayCoercion.dispatch_join
#print axioms JsProof.Test262.ArrayCoercion.stepped
#print axioms JsProof.Test262.ArrayCoercion.sound
#print axioms JsProof.Test262.ArrayCoercion.Staged.passBoth

end JsProof.Test262.ArrayCoercion.Checks
