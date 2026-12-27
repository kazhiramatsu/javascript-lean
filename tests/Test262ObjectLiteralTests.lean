import Test262ObjectLiteralFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ObjectLiteral.lexAll
#print axioms JsProof.Test262.ObjectLiteral.parse
#print axioms JsProof.Test262.ObjectLiteral.Program.check
#print axioms JsProof.Test262.ObjectLiteral.Program.run
#print axioms JsProof.Test262.ObjectLiteral.Program.Success
#print axioms JsProof.Test262.ObjectLiteral.Pass
#print axioms JsProof.Test262.ObjectLiteral.Step
#print axioms JsProof.Test262.ObjectLiteral.Defined
#print axioms JsProof.Test262.ObjectLiteral.Linked
#print axioms JsProof.Test262.ObjectLiteral.Sequence
#print axioms JsProof.Test262.ObjectLiteral.Installed
#print axioms JsProof.Test262.ObjectLiteral.Built
#print axioms JsProof.Test262.ObjectLiteral.Executed
#print axioms JsProof.Test262.ObjectLiteral.Run
#print axioms JsProof.Test262.ObjectLiteral.Evaluated
#print axioms JsProof.Test262.ObjectLiteral.Unresolvable
#print axioms JsProof.Test262.ObjectLiteral.verifyAt
#print axioms JsProof.Test262.ObjectLiteral.Expr.eval
#print axioms JsProof.Test262.ObjectLiteral.Initial.eval
#print axioms JsProof.Test262.ObjectLiteral.execute
#print axioms JsProof.Test262.ObjectLiteral.Term.eval
#print axioms JsProof.Test262.ObjectLiteral.Entry.run
#print axioms JsProof.Test262.ObjectLiteral.callback
#print axioms JsProof.Test262.ObjectLiteral.put
#print axioms JsProof.Test262.ObjectLiteral.link
#print axioms JsProof.Test262.ObjectLiteral.newCallback
#print axioms JsProof.Test262.ObjectLiteral.build
#print axioms JsProof.Test262.ObjectLiteral.readAt
#print axioms JsProof.Test262.ObjectLiteral.writeAt
#print axioms JsProof.Test262.ObjectLiteral.snapshot
#print axioms JsProof.Test262.ObjectLiteral.Source.create
#print axioms JsProof.Test262.ObjectLiteral.readAt_sound
#print axioms JsProof.Test262.ObjectLiteral.Inner
#print axioms JsProof.Test262.ObjectLiteral.Program
#print axioms JsProof.Test262.ObjectLiteral.allowed
#print axioms JsProof.Test262.ObjectLiteral.inner_exact
#print axioms JsProof.Test262.ObjectLiteral.inner_source
#print axioms JsProof.Test262.ObjectLiteral.declaration
#print axioms JsProof.Test262.ObjectLiteral.written
#print axioms JsProof.Test262.ObjectLiteral.shadow_inherited
#print axioms JsProof.Test262.ObjectLiteral.callback_effect
#print axioms JsProof.Test262.ObjectLiteral.Delta.effect_of_allowed
#print axioms JsProof.Test262.ObjectLiteral.put_sound
#print axioms JsProof.Test262.ObjectLiteral.Defined.final
#print axioms JsProof.Test262.ObjectLiteral.link_sound
#print axioms JsProof.Test262.ObjectLiteral.Linked.final
#print axioms JsProof.Test262.ObjectLiteral.prototype_sound
#print axioms JsProof.Test262.ObjectLiteral.fresh_spec
#print axioms JsProof.Test262.ObjectLiteral.newCallback_spec
#print axioms JsProof.Test262.ObjectLiteral.prototype_no_inference
#print axioms JsProof.Test262.ObjectLiteral.Entry.run_sound
#print axioms JsProof.Test262.ObjectLiteral.entries_sound
#print axioms JsProof.Test262.ObjectLiteral.build_sound
#print axioms JsProof.Test262.ObjectLiteral.evaluate_sound
#print axioms JsProof.Test262.ObjectLiteral.writeAt_sound
#print axioms JsProof.Test262.ObjectLiteral.snapshot_sound
#print axioms JsProof.Test262.ObjectLiteral.verifyAt_sound
#print axioms JsProof.Test262.ObjectLiteral.Initial.eval_sound
#print axioms JsProof.Test262.ObjectLiteral.step_sound
#print axioms JsProof.Test262.ObjectLiteral.execute_sound
#print axioms JsProof.Test262.ObjectLiteral.missing_sound
#print axioms JsProof.Test262.ObjectLiteral.executed
#print axioms JsProof.Test262.ObjectLiteral.success
#print axioms JsProof.Test262.ObjectLiteral.pass
#print axioms JsProof.Test262.ObjectLiteral.reserves
#print axioms JsProof.Test262.ObjectLiteral.initialized
#print axioms JsProof.Test262.ObjectLiteral.global_script
#print axioms JsProof.Test262.ObjectLiteral.computed_proto_is_data
#print axioms JsProof.Test262.ObjectLiteral.proto_is_not_data
#print axioms JsProof.Test262.ObjectLiteral.shorthand_is_data
#print axioms JsProof.Test262.ObjectLiteral.prototype_frame
#print axioms JsProof.Test262.ObjectLiteral.overwrite
#print axioms JsProof.Test262.ObjectLiteral.repeated_get
#print axioms JsProof.Test262.ObjectLiteral.repeated_set
#print axioms JsProof.Test262.ObjectLiteral.replace_by_data
#print axioms JsProof.Test262.ObjectLiteral.signed_zero

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check true)

-- Successful definitions and assertions.
example : accepted "var a={n:1,n:3};assert.sameValue(a[\"n\"],3);" = true := by kernel_rfl
example : accepted "var a={n:1,get n(){return 3;}};assert.sameValue(a[\"n\"],3);" = true := by kernel_rfl
example : accepted "var a={get n(){return 3;},n:3};assert.sameValue(a[\"n\"],3);" = true := by kernel_rfl
example : accepted "var a={['n']:3};assert.sameValue(a[\"n\"],3);" = true := by kernel_rfl
example : accepted "var n=3;var a={n,n};assert.sameValue(a[\"n\"],3);" = true := by kernel_rfl
example : accepted "var a={n:0,get n(){return 3;},set n(x){seen=x;}};assert.sameValue(a[\"n\"],3);" = true := by kernel_rfl
example : accepted "var seen;var a={n:1,set n(x){seen=x;},get n(){return 3;}};a[\"n\"]=5;assert.sameValue(seen,5);" = true := by kernel_rfl
example : accepted "var seen;var a={set n(x){seen=x;},get n(){},set n(x){seen=x;}};a[\"n\"]=5;assert.sameValue(seen,5);" = true := by kernel_rfl
example : accepted "var e=2;var a={ get m(){ return e; }, set m(v){ e=v; } };a.m=-0;assert.sameValue(e,-0);assert.sameValue(a.m,-0);" = true := by kernel_rfl
example : accepted "var a={set n(x){seen=x;}};var d=Object.getOwnPropertyDescriptor(a,\"n\");assert.sameValue(d.get,undefined);" = true := by kernel_rfl
example : accepted "var a={ get n(){return 7;} };var d=Object.getOwnPropertyDescriptor(a,\"n\");verifyProperty(a,\"n\",{enumerable:true,configurable:true});assert.sameValue(d.get(),7);" = true := by kernel_rfl
example : accepted "var a={n:'a'};verifyProperty(a,\"n\",{value:'a',writable:true,enumerable:true,configurable:true});assert.sameValue(Object.getOwnPropertyDescriptor(a,'n'),undefined);" = true := by kernel_rfl
example : accepted "var a;eval(\"a={n:5,n:2};\");assert.sameValue(a.n,2);" = true := by kernel_rfl
example : accepted "var p={}; var a={['__proto__']:3,__proto__:p};assert.sameValue(Object.getPrototypeOf(a),p);assert.sameValue(a.__proto__,3);" = true := by kernel_rfl
example : accepted "var a={__proto__:function(){}};assert.sameValue(Object.getPrototypeOf(a).name,'');" = true := by kernel_rfl
example : accepted "var a={get __proto__(){return 1;}};assert.sameValue(a.__proto__,1);" = true := by kernel_rfl
example : accepted "var a={__proto__:null,['__proto__']:1};assert(Object.prototype.hasOwnProperty.call(a,\"__proto__\"));assert.sameValue(Object.getPrototypeOf(a),null);" = true := by kernel_rfl
example : accepted "var result={};var __proto__=5;var a={__proto__,__proto__};assert.sameValue(a[\"__proto__\"],5);" = true := by kernel_rfl
example : accepted "var a={get random(){return 1;},get [2](){return 5;}};assert.sameValue(a[2],5);" = true := by kernel_rfl
example : accepted "var u={};var a={__proto__:u};assert.sameValue(Object.getPrototypeOf(a),u);assert.sameValue(Object.getOwnPropertyDescriptor(a,'__proto__'),undefined);" = true := by kernel_rfl
example : accepted "var u={};var a={__proto__:undefined};assert.sameValue(Object.getPrototypeOf(a),Object.prototype);assert.sameValue(Object.getOwnPropertyDescriptor(a,'__proto__'),undefined);" = true := by kernel_rfl
example : accepted "var u={};var a={__proto__:Symbol('x')};assert.sameValue(Object.getPrototypeOf(a),Object.prototype);assert.sameValue(Object.getOwnPropertyDescriptor(a,'__proto__'),undefined);" = true := by kernel_rfl
example : accepted "assert.throws(ReferenceError,function(){var hold={sky};});" = true := by kernel_rfl
example : accepted "var a={n:-0};\nif (a.n !== 0) { throw new Test262Error('zero'); }" = true := by kernel_rfl
example : accepted "var a={get n(){return/**/3;}};assert.sameValue(a[\"n\"],3);" = true := by kernel_rfl
example : accepted "var a={n:3.};assert.sameValue(a[\"n\"],3);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "var a={n:3,n:1};assert.sameValue(a[\"n\"],3);" = false := by kernel_rfl
example : accepted "var a={get n(){return 3;},n:0};assert.sameValue(a[\"n\"],3);" = false := by kernel_rfl
example : accepted "var a={n:3,set n(x){}};assert.sameValue(a[\"n\"],3);" = false := by kernel_rfl
example : accepted "var seen;var a={set n(x){seen=x;},n:3};a[\"n\"]=5;assert.sameValue(seen,5);" = false := by kernel_rfl
example : accepted "var seen;var a={set n(x){seen=x;},set n(v){seen=0;}};a[\"n\"]=5;assert.sameValue(seen,5);" = false := by kernel_rfl
example : accepted "var a={n:0};assert.sameValue(a[\"n\"],-0);" = false := by kernel_rfl
example : accepted "var e=2;var a={ get m(){ return e; }, set m(v){ e=v; } };a.m=-0;assert.sameValue(e,0);" = false := by kernel_rfl
example : accepted "var a={['__proto__']:5};assert.sameValue(Object.getPrototypeOf(a),null);" = false := by kernel_rfl
example : accepted "var a={__proto__:null};assert(Object.prototype.hasOwnProperty.call(a,\"__proto__\"));" = false := by kernel_rfl
example : accepted "var a={__proto__:function(){}};assert.sameValue(Object.getPrototypeOf(a).name,'__proto__');" = false := by kernel_rfl
example : accepted "var a={n:1};verifyProperty(a,\"n\",{value:2,writable:true,enumerable:true,configurable:true});" = false := by kernel_rfl
example : accepted "var a={n:1};var d=Object.getOwnPropertyDescriptor(a,\"n\");assert.sameValue(d.get,4);" = false := by kernel_rfl
example : accepted "var a={n:1};assert.sameValue(a instanceof Object,false);" = false := by kernel_rfl
example : accepted "assert.throws(ReferenceError,function(){var hold={Object};});" = false := by kernel_rfl
example : accepted "assert.throws(ReferenceError,function(){var abc={abc};});" = false := by kernel_rfl

-- Line restrictions, malformed fields and duplicate declarations.
example : accepted "var a={__proto__:null,'__proto__':{}};" = false := by kernel_rfl
example : accepted "var a={__proto__:2,__proto__:false};" = false := by kernel_rfl
example : accepted "var a={get n(t){return t;}};" = false := by kernel_rfl
example : accepted "var a={set n(){}};" = false := by kernel_rfl
example : accepted "void {set n(x,y){}};" = false := by kernel_rfl
example : accepted "var a={n:01e};" = false := by kernel_rfl
example : accepted "var a={n:1x};" = false := by kernel_rfl
example : accepted "var a={n:1,...};" = false := by kernel_rfl
example : accepted "var a={n:true,,};" = false := by kernel_rfl
example : accepted "var a={get x(){return==3;}};" = false := by kernel_rfl
example : accepted "var a={};if(a ! == 1){throw new Test262Error('message');}" = false := by kernel_rfl
example : accepted "var a={};if(a !== 1){throw\nnew Test262Error('message');}" = false := by kernel_rfl
example : accepted "var a={n:1};/*unfinished" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "var a={n:1};eval('a.n=2;');" = false := by kernel_rfl
example : accepted "eval(\"({__proto__:0,__proto__:1});\");" = false := by kernel_rfl
example : accepted "eval(\"({a:1});bad\");" = false := by kernel_rfl
example : accepted "var a={get n(){return\n3;}};" = false := by kernel_rfl
example : accepted "var a={get n(){return/*\n*/3;}};" = false := by kernel_rfl
example : accepted "var a={};a.__proto__=null;" = false := by kernel_rfl
example : accepted "var a={};assert.sameValue(a.__proto__,Object.prototype);" = false := by kernel_rfl
example : accepted "var a={get n(){return this.y;}};" = false := by kernel_rfl
example : accepted "var a={n(){return 4;}};" = false := by kernel_rfl
example : accepted "var a={['x'+'y']:1};" = false := by kernel_rfl
example : accepted "var a={};Object.setPrototypeOf(a,null);" = false := by kernel_rfl
example : accepted "var Object={};" = false := by kernel_rfl
example : accepted "var verifyProperty={};" = false := by kernel_rfl
example : accepted "var a={x:1};a.run();" = false := by kernel_rfl
example : accepted "var a={...b};" = false := by kernel_rfl
example : accepted "var a={n:1};var b=(a.n=2);" = false := by kernel_rfl
example : accepted "var a={x:1};'unread';" = false := by kernel_rfl
example : accepted "var a={n:1};debugger;" = false := by kernel_rfl
example : accepted "var a={get hasOwnProperty(){return 1;}};assert(a.hasOwnProperty('hasOwnProperty'));" = false := by kernel_rfl
example : accepted "var a={n:1};var setValue=Function('return a.n');" = false := by kernel_rfl


example : (parse (match lexAll "var a={x:1};verifyProperty(a,'x',{value:1,writable:true,enumerable:true,configurable:true});" with
    | .ok ts => ts
    | .error _ => [])).any (fun p => p.check false) = false := by kernel_rfl

example : missing (some "__proto__") "__proto__" = false := by kernel_rfl
example : missing none "Object" = false := by kernel_rfl
example : missing none "unresolvedRef" = true := by kernel_rfl
example : validLiteral [.data false protoKey .object,.data false protoKey (.ref (.value .null))] =
    false := by kernel_rfl
example : validLiteral [.shorthand "__proto__",.data false protoKey .object,.data true protoKey .object] =
    true := by kernel_rfl

end Tests
end JsProof.Test262.ObjectLiteral
