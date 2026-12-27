import Test262Sort
import Test262Reflexivity

/-! ECMA-262, 16th edition. Singleton in-place sort still reads
and writes the existing element. A later draft skips both operations.
Keep these edition tests separate from the cross-engine controls. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SortScripts.Edition

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check false ss)
    | none => none
  | .error _ => none

theorem empty : checked r#"var y=[];var x={length:0};Object.defineProperty(x,'0',{get(){y[0]=1;return 7;},set(v){y[1]=2;this.foo=v;}});var out=Array.prototype.sort.call(x);assert.sameValue(x,out);assert.sameValue(y.length,0);"# = some true := by kernel_rfl

theorem singleton : checked r#"var y=[];var x={length:1};Object.defineProperty(x,'0',{get(){y[0]=1;return 7;},set(v){y[1]=2;this.foo=v;}});var out=Array.prototype.sort.call(x);assert.sameValue(x,out);assert.sameValue(x.foo,7);assert.sameValue(y[0],1);assert.sameValue(y[1],2);"# = some true := by kernel_rfl

theorem two : checked r#"var y=[];var x={length:2};Object.defineProperty(x,'0',{get(){y[0]=1;return 7;},set(v){y[1]=2;this.foo=v;}});var out=Array.prototype.sort.call(x);assert.sameValue(x,out);assert.sameValue(x.foo,7);assert.sameValue(y[0],1);assert.sameValue(y[1],2);"# = some true := by kernel_rfl

theorem noShortCircuit : checked r#"var y=[];var x={length:1};Object.defineProperty(x,'0',{get(){y[0]=1;return 7;},set(v){y[1]=2;this.foo=v;}});var out=Array.prototype.sort.call(x);assert.sameValue(y.length,0);"# = some false := by kernel_rfl

theorem copyEmpty : checked r#"var y=[];var x={length:0};Object.defineProperty(x,'0',{get(){y[0]=1;return 7;},set(v){y[1]=2;this.foo=v;}});var out=Array.prototype.toSorted.call(x);assert.notSameValue(x,out);assert.sameValue(out.length,0);assert.sameValue(y.length,0);"# = some true := by kernel_rfl

theorem copySingleton : checked r#"var y=[];var x={length:1};Object.defineProperty(x,'0',{get(){y[0]=1;return 7;},set(v){y[1]=2;this.foo=v;}});var out=Array.prototype.toSorted.call(x);assert.notSameValue(x,out);assert.sameValue(out[0],7);assert.sameValue(y.length,1);assert.sameValue(x.foo,undefined);"# = some true := by kernel_rfl

theorem copyTwo : checked r#"var y=[];var x={length:2};Object.defineProperty(x,'0',{get(){y[0]=1;return 7;},set(v){y[1]=2;this.foo=v;}});var out=Array.prototype.toSorted.call(x);assert.notSameValue(x,out);assert.sameValue(out[0],7);assert.sameValue(out[1],undefined);assert.sameValue(out.hasOwnProperty(1),true);assert.sameValue(y.length,1);"# = some true := by kernel_rfl

theorem lockedSingleton : checked r#"var x=Object.freeze([7]);assert.throws(TypeError,function(){x.sort();});"# = some true := by kernel_rfl

theorem lockedNotNormal : checked r#"var x=Object.freeze([7]);x.sort();assert.sameValue(x[0],7);"# = some false := by kernel_rfl

end JsProof.Test262.SortScripts.Edition

#print axioms JsProof.Test262.SortScripts.Edition.empty
#print axioms JsProof.Test262.SortScripts.Edition.singleton
#print axioms JsProof.Test262.SortScripts.Edition.two
#print axioms JsProof.Test262.SortScripts.Edition.noShortCircuit
#print axioms JsProof.Test262.SortScripts.Edition.copyEmpty
#print axioms JsProof.Test262.SortScripts.Edition.copySingleton
#print axioms JsProof.Test262.SortScripts.Edition.copyTwo
#print axioms JsProof.Test262.SortScripts.Edition.lockedSingleton
#print axioms JsProof.Test262.SortScripts.Edition.lockedNotNormal
