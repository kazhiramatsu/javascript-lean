import Test262EnumerateClaims
import Test262Reflexivity

/-!
Synthetic Script regressions. Check property order, array density, error routing and the visibility of getter effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Enumerate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Enumerate.create
#print axioms JsProof.Objects.Enumerate.run
#print axioms JsProof.Objects.Enumerate.runPhase
#print axioms JsProof.Objects.Enumerate.program
#print axioms JsProof.Objects.Enumerate.fromKeys
#print axioms JsProof.Objects.Enumerate.walk
#print axioms JsProof.Objects.Enumerate.visit
#print axioms JsProof.Objects.Enumerate.Executes
#print axioms JsProof.Objects.Enumerate.Enumerates
#print axioms JsProof.Objects.Enumerate.Created
#print axioms JsProof.Objects.Enumerate.ResultArray
#print axioms JsProof.Objects.Enumerate.ordinary
#print axioms JsProof.Objects.Enumerate.created
#print axioms JsProof.Objects.Enumerate.create_small
#print axioms JsProof.Objects.Enumerate.Created.length
#print axioms JsProof.Objects.Enumerate.dense_at
#print axioms JsProof.Objects.Enumerate.Created.index
#print axioms JsProof.Objects.Enumerate.Executes.runs
#print axioms JsProof.Objects.Enumerate.phase_iff
#print axioms JsProof.Objects.Enumerate.Executes.deterministic
#print axioms JsProof.Objects.Enumerate.run_iff
#print axioms JsProof.Objects.Enumerate.Enumerates.deterministic
#print axioms JsProof.Objects.Enumerate.object_start
#print axioms JsProof.Objects.Enumerate.nullish
#print axioms JsProof.Objects.Enumerate.reflect_primitive
#print axioms JsProof.Objects.Enumerate.asked
#print axioms JsProof.Objects.Enumerate.request_failed
#print axioms JsProof.Objects.Enumerate.request_thrown
#print axioms JsProof.Objects.Enumerate.snapshot
#print axioms JsProof.Objects.Enumerate.keys_failed
#print axioms JsProof.Objects.Enumerate.keys_thrown
#print axioms JsProof.Objects.Enumerate.skip_symbol
#print axioms JsProof.Objects.Enumerate.skip_hidden
#print axioms JsProof.Objects.Enumerate.key_visible
#print axioms JsProof.Objects.Enumerate.value_visible
#print axioms JsProof.Objects.Enumerate.entry_visible
#print axioms JsProof.Objects.Enumerate.own_thrown
#print axioms JsProof.Objects.Enumerate.read_thrown
#print axioms JsProof.Objects.Enumerate.ResultArray.prepend
#print axioms JsProof.Objects.Enumerate.Executes.array
#print axioms JsProof.Objects.Enumerate.Enumerates.array
#print axioms JsProof.Objects.Enumerate.ResultArray.shape
#print axioms JsProof.Objects.Enumerate.front
#print axioms JsProof.Objects.Enumerate.walk_keys
#print axioms JsProof.Objects.Enumerate.packed
#print axioms JsProof.Objects.Enumerate.keys
#print axioms JsProof.Objects.Enumerate.names
#print axioms JsProof.Objects.Enumerate.symbols
#print axioms JsProof.Objects.Enumerate.reflect
#print axioms JsProof.Test262.Enumerate.lexAll
#print axioms JsProof.Test262.Enumerate.parse
#print axioms JsProof.Test262.Enumerate.Read.command
#print axioms JsProof.Test262.Enumerate.Read.fields
#print axioms JsProof.Test262.Enumerate.Read.getter
#print axioms JsProof.Test262.Enumerate.Read.mapKeys
#print axioms JsProof.Test262.Enumerate.Input.eval
#print axioms JsProof.Test262.Enumerate.Effect.apply
#print axioms JsProof.Test262.Enumerate.View.eval
#print axioms JsProof.Test262.Enumerate.setField
#print axioms JsProof.Test262.Enumerate.patchFields
#print axioms JsProof.Test262.Enumerate.ops
#print axioms JsProof.Test262.Enumerate.step
#print axioms JsProof.Test262.Enumerate.Step
#print axioms JsProof.Test262.Enumerate.request
#print axioms JsProof.Test262.Enumerate.Request
#print axioms JsProof.Test262.Enumerate.same
#print axioms JsProof.Test262.Enumerate.compare
#print axioms JsProof.Test262.Enumerate.execute
#print axioms JsProof.Test262.Enumerate.Ran
#print axioms JsProof.Test262.Enumerate.Program.check
#print axioms JsProof.Test262.Enumerate.Program.Success
#print axioms JsProof.Test262.Enumerate.Pass
#print axioms JsProof.Test262.Enumerate.getter
#print axioms JsProof.Test262.Enumerate.getter_removes
#print axioms JsProof.Test262.Enumerate.getter_effects
#print axioms JsProof.Test262.Enumerate.data_read
#print axioms JsProof.Test262.Enumerate.firsts_length
#print axioms JsProof.Test262.Enumerate.request_iff
#print axioms JsProof.Test262.Enumerate.Request.caught
#print axioms JsProof.Test262.Enumerate.Request.created
#print axioms JsProof.Test262.Enumerate.same_iff
#print axioms JsProof.Test262.Enumerate.compare_iff
#print axioms JsProof.Test262.Enumerate.step_iff
#print axioms JsProof.Test262.Enumerate.execute_iff
#print axioms JsProof.Test262.Enumerate.Ran.unique
#print axioms JsProof.Test262.Enumerate.check_iff
#print axioms JsProof.Test262.Enumerate.pass
#print axioms JsProof.Test262.Enumerate.Ran.focus
#print axioms JsProof.Test262.Enumerate.Request.consequence
#print axioms JsProof.Test262.Enumerate.Program.Success.calls
#print axioms JsProof.Test262.Enumerate.Pass.calls

namespace Tests

def accepts (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Both required variants succeed.
example : accepts "var o={a:1,get b(){delete this.c; return 2;},c:3};assert.compareArray(Object.values(o),[1,2]);assert.compareArray(Reflect.ownKeys(o),['a','b']);" = true := by kernel_rfl
example : accepts "var o={get x(){this.z=7;return 1;},y:2};assert.compareArray(Object.keys(o),['x','y']);assert.compareArray(Reflect.ownKeys(o),['x','y']);" = true := by kernel_rfl
example : accepts "var o={get x(){Object.defineProperty(this,'y',{enumerable:false});return 1;},y:2};var p=Object.entries(o);assert.sameValue(p.length,1);assert.sameValue(p[0][0],'x');assert.sameValue(p[0][1],1);" = true := by kernel_rfl
example : accepts "var s=Symbol('x');var o={a:true,[s]:1};assert.compareArray(Reflect.ownKeys(o),['a',s]);assert.compareArray(Object.getOwnPropertyNames(o),['a']);assert.compareArray(Object.getOwnPropertySymbols(o),[s]);" = true := by kernel_rfl
example : accepts "var a=Object.keys({x:1});a[0]='y';assert.sameValue(a[0],'y');" = true := by kernel_rfl
example : accepts "assert.compareArray(Object.values('\\uD834\\uDD1E'),['\\uD834','\\uDD1E']);" = true := by kernel_rfl
example : accepts "var o={a:1};Object.defineProperty(o,'a',{enumerable:false});assert.compareArray(Object.keys(o),[]);" = true := by kernel_rfl
example : accepts "var f=()=>{};Object.defineProperty(f,'name',{enumerable:true});assert.compareArray(Object.values(f),['f']);" = true := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Reflect.ownKeys('x');});" = true := by kernel_rfl
example : accepts "let count=0;assert.throws(TypeError,()=>{count++;Object.keys(null);});assert.sameValue(count,1);" = true := by kernel_rfl
example : accepts "var parent={x:true};var o=Object.create(parent);o.y=false;assert.compareArray(Object.keys(o),['y']);" = true := by kernel_rfl
example : accepts "var a=[1,,3];assert.compareArray(Object.getOwnPropertyNames(a),['0','2','length']);" = true := by kernel_rfl

-- A mismatch prevents certification.
example : accepts "var o={get a(){delete this.b;return 1;},b:2};assert.compareArray(Object.values(o),[1,2]);" = false := by kernel_rfl
example : accepts "var o={get a(){this.c=3;return 1;},b:2};assert.compareArray(Object.values(o),[1,2,3]);" = false := by kernel_rfl
example : accepts "var o={get a(){this.c=3;return 1;},b:2};assert.compareArray(Object.keys(o),['a','b','c']);" = false := by kernel_rfl
example : accepts "var x=Symbol('a');var y=Symbol('a');var o={[x]:0};assert.compareArray(Object.getOwnPropertySymbols(o),[y]);" = false := by kernel_rfl
example : accepts "var o={a:1};Object.defineProperty(o,'a',{enumerable:false});assert.compareArray(Object.keys(o),['a']);" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Object.keys('x');});" = false := by kernel_rfl
example : accepts "var v=Object.values({a:-0});assert.sameValue(v[0],0);" = false := by kernel_rfl
example : accepts "var a=Object.entries({a:1});assert.sameValue(Array.isArray(a[0]),false);" = false := by kernel_rfl
example : accepts "let count=0;assert.throws(TypeError,()=>{count++;Object.entries(null);});assert.sameValue(count,0);" = false := by kernel_rfl

-- Malformed statements and line-restricted productions.
example : accepts "var o={x:1 y:2};Object.keys(o);" = false := by kernel_rfl
example : accepts "assert.compareArray(Object.keys('a'),['0'];" = false := by kernel_rfl
example : accepts "var f=()\n=>{};Object.keys(f);" = false := by kernel_rfl
example : accepts "var o={};Object.defineProperty(o,'a',{value:1}) o.b=2;Object.keys(o);" = false := by kernel_rfl

-- Conservative exclusions and shadowing.
example : accepts "var o={get x(){return\n1;}};Object.values(o);" = false := by kernel_rfl
example : accepts "var Object={};Object.keys(null);" = false := by kernel_rfl
example : accepts "var o={__proto__:{a:1},b:2};Object.keys(o);" = false := by kernel_rfl
example : accepts "var a=()=>{};a.caller=1;Object.keys(a);" = false := by kernel_rfl
example : accepts "var a=()=>{};a.arguments=2;Object.keys(a);" = false := by kernel_rfl
example : accepts "var o={};o.__proto__='x';Object.keys(o);" = false := by kernel_rfl
example : accepts "var o={};Object.defineProperty(o,'a',{enumerable:true,enumerable:false});Object.keys(o);" = false := by kernel_rfl
example : accepts "var o={get x(){return 1+2;}};Object.values(o);" = false := by kernel_rfl
example : accepts "var o={};Object.keys(o);throw 1;" = false := by kernel_rfl
example : accepts "var bad={};assert.throws(TypeError,function(){Reflect.ownKeys(eval('bad'));});" = false := by kernel_rfl
example : accepts "var o={};Object.defineProperty(o,'x',{get:function(){throw new TypeError();}});Object.values(o);" = false := by kernel_rfl
example : accepts "var a=Object.keys({a:1});a[5]='c';Object.keys(a);" = false := by kernel_rfl
example : accepts "var a=Object.keys({a:1});Object.defineProperty(a,'length',{value:0});Object.keys(a);" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Object.keys(unknown);});" = false := by kernel_rfl
example : accepts "var o={};assert.sameValue(o,o);" = false := by kernel_rfl

end Tests
end JsProof.Test262.Enumerate
