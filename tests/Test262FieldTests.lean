import Test262Field
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fields
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.Fields.lexAll
#print axioms JsProof.Test262.Classes.Fields.parse
#print axioms JsProof.Test262.Classes.Fields.Program.check
#print axioms JsProof.Test262.Classes.Fields.Pass
#print axioms JsProof.Test262.Classes.Fields.Tested
#print axioms JsProof.Test262.Classes.Fields.Expr.eval
#print axioms JsProof.Test262.Classes.Fields.Probe.run
#print axioms JsProof.Test262.Classes.Fields.no_escaped_keyword
#print axioms JsProof.Test262.Classes.Fields.end_source
#print axioms JsProof.Test262.Classes.Fields.cannot_continue
#print axioms JsProof.Test262.Classes.Fields.parsed_probe
#print axioms JsProof.Test262.Classes.Fields.splitBind
#print axioms JsProof.Test262.Classes.Fields.function_fresh
#print axioms JsProof.Test262.Classes.Fields.new_symbol
#print axioms JsProof.Test262.Classes.Fields.Bounded.extend
#print axioms JsProof.Test262.Classes.Fields.bounded_bindings
#print axioms JsProof.Test262.Classes.Fields.resolved
#print axioms JsProof.Test262.Classes.Fields.symbol_reference
#print axioms JsProof.Test262.Classes.Fields.symbol_distinct
#print axioms JsProof.Test262.Classes.Fields.resolution
#print axioms JsProof.Test262.Classes.Fields.created
#print axioms JsProof.Test262.Classes.Fields.ignores_inherited
#print axioms JsProof.Test262.Classes.Fields.initialize_iff
#print axioms JsProof.Test262.Classes.Fields.Initializes.preserves
#print axioms JsProof.Test262.Classes.Fields.instantiated
#print axioms JsProof.Test262.Classes.Fields.Subject.ready
#print axioms JsProof.Test262.Classes.Fields.numeric_trial
#print axioms JsProof.Test262.Classes.Fields.trial_different
#print axioms JsProof.Test262.Classes.Fields.Tested.text
#print axioms JsProof.Test262.Classes.Fields.trip_tested
#print axioms JsProof.Test262.Classes.Fields.Probe.matches_value
#print axioms JsProof.Test262.Classes.Fields.Probe.verified
#print axioms JsProof.Test262.Classes.Fields.Probe.Verified.deleted
#print axioms JsProof.Test262.Classes.Fields.Reference.presence
#print axioms JsProof.Test262.Classes.Fields.target_stable
#print axioms JsProof.Test262.Classes.Fields.Probe.Verified.absent
#print axioms JsProof.Test262.Classes.Fields.Reference.reads
#print axioms JsProof.Test262.Classes.Fields.evaluated
#print axioms JsProof.Test262.Classes.Fields.passed
#print axioms JsProof.Test262.Classes.Fields.completed
#print axioms JsProof.Test262.Classes.Fields.Completes.count
#print axioms JsProof.Test262.Classes.Fields.Completes.at_check
#print axioms JsProof.Test262.Classes.Fields.Completes.at_probe
#print axioms JsProof.Test262.Classes.Fields.Program.sound
#print axioms JsProof.Test262.Classes.Fields.pass
#print axioms JsProof.Test262.Classes.Fields.is_some

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any Program.check

-- Successful definitions and assertions.
example : accepted "class Q{a;}const x=new Q();verifyProperty(x,\"a\",{value:undefined,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a=0;}const x=new Q();verifyProperty(x,\"a\",{value:0,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a=9007199254740991;}const x=new Q();verifyProperty(x,\"a\",{value:9007199254740991,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a=\"unlikelyValue\";}const x=new Q();verifyProperty(x,\"a\",{value:\"unlikelyValue\",enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a='t';}const x=new Q();verifyProperty(x,\"a\",{value:\"t\",enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a=false;}const x=new Q();verifyProperty(x,\"a\",{value:false,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a=null;}const x=new Q();verifyProperty(x,\"a\",{value:null,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a\nb=4}const x=new Q();verifyProperty(x,\"a\",{value:undefined,enumerable:true,configurable:true,writable:true});verifyProperty(x,\"b\",{value:4,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a=1\n b=2}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});verifyProperty(x,\"b\",{value:2,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a=1/*\n*/ b=2}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});verifyProperty(x,\"b\",{value:2,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a=1// newline\r\n b=2}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});verifyProperty(x,\"b\",{value:2,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{static=1;}const x=new Q();verifyProperty(x,\"static\",{value:1,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{static static=2;}const x=new Q();verifyProperty(Q,\"static\",{value:2,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{static\nb=3;}const x=new Q();verifyProperty(Q,\"b\",{value:3,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{0=1;}const x=new Q();verifyProperty(x,0,{value:1,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{['non word']=1;}const x=new Q();verifyProperty(x,\"non word\",{value:1,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{['\\uD800']=3;}const x=new Q();verifyProperty(x,\"\\uD800\",{value:3,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a=1; ['a']=2;}const x=new Q();verifyProperty(x,\"a\",{value:2,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "const key='a';class Q{[key]=false;}const x=new Q();verifyProperty(x,\"a\",{value:false,enumerable:true,configurable:true,writable:true});assert(!Object.prototype.hasOwnProperty.call(x,key));" = true := by kernel_rfl
example : accepted "let z=Symbol();let y=Symbol();class Q{[y]=1; [z]=2;}const x=new Q();verifyProperty(x,z,{value:2,enumerable:true,configurable:true,writable:true});verifyProperty(x,y,{value:1,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "const fn=function(){}\nclass Q{a=fn;}const x=new Q();verifyProperty(x,\"a\",{value:fn,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "let f=function(){};let g=function(){};class Q{a=g;}const x=new Q();verifyProperty(x,\"a\",{value:g,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class A{m(){return 18;}m=1;}var a=new A();assert.sameValue(a.m,1);verifyProperty(a,\"m\",{value:1,enumerable:true,configurable:true,writable:true});assert.sameValue(a.m,A.prototype.m);assert.sameValue(a.m(),18);verifyProperty(A.prototype,\"m\",{enumerable:false,configurable:true,writable:true});assert.sameValue(a.m,undefined);" = true := by kernel_rfl
example : accepted "class A{*g(){return 35;}}var a=new A();assert.sameValue(a.g().next().value,35);verifyProperty(A.prototype,\"g\",{enumerable:false,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "const Q=class {static *m(){return 'x';}}\nassert.sameValue(Q.m().next().value,'x');verifyProperty(Q,\"m\",{enumerable:false,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Q{a=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});assert.sameValue(x.a,undefined);" = true := by kernel_rfl
example : accepted "class A{a=1;static a=2;}let a=new A();verifyProperty(a,\"a\",{value:1,enumerable:true,configurable:true,writable:true});verifyProperty(A,\"a\",{value:2,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class A{a=1;}let x=new A();assert(Object.prototype.hasOwnProperty.call(x,'a'));verifyProperty(x,'a',{value:1,enumerable:true,configurable:true,writable:true});" = true := by kernel_rfl
example : accepted "class Z{static ['a']=true}verifyProperty(Z,'a',{configurable:true,writable:true,value:true,enumerable:true,});" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "class Q{a=1;}const x=new Q();verifyProperty(x,\"a\",{value:2,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a;}const x=new Q();verifyProperty(x,\"a\",{value:null,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{b=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});verifyProperty(x,'a',{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});assert.sameValue(x.a,1);" = false := by kernel_rfl
example : accepted "class Q{a=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});assert(Object.prototype.hasOwnProperty.call(x,'a'));" = false := by kernel_rfl
example : accepted "class Q{static a=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=1;}const x=new Q();verifyProperty(Q,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{m(){return 1;}}var x=new Q();assert.sameValue(x.m(),2);verifyProperty(Q.prototype,'m',{enumerable:false,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{m(){return 1;}}verifyProperty(Q.prototype,'m',{enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "let f=function(){};let g=function(){};class Q{a=g;}const x=new Q();verifyProperty(x,\"a\",{value:f,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "const y=Symbol();const z=Symbol();class Q{[y]=1; [z]=2;}const x=new Q();verifyProperty(x,z,{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "const y=Symbol();class Q{[y]=1;}const x=new Q();verifyProperty(x,'y',{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{ *g(){return 1;} }var x=new Q();assert.sameValue(x.g().next().value,2);verifyProperty(Q.prototype,'g',{enumerable:false,configurable:true,writable:true});" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "class Q{a b=1;}const x=new Q();verifyProperty(x,\"a\",{value:undefined,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=1 b=2;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a/* */b=1;}const x=new Q();verifyProperty(x,\"a\",{value:undefined,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "var X=class {a=1;} let x=new X();verifyProperty(x,'a',{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "let x='a';class Q{[x]=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "const a=Symbol();let a=Symbol();class Q{[a]=1;}const x=new Q();verifyProperty(x,a,{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{constructor=1;}const x=new Q();verifyProperty(x,\"constructor\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{static prototype=1;}const x=new Q();verifyProperty(Q,\"prototype\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "class Q{a=1\n[0]=3;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=2\n*g(){return 2}}const x=new Q();verifyProperty(x,\"a\",{value:2,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=x;}const x=new Q();verifyProperty(x,\"a\",{value:undefined,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=unknown;}const x=new Q();verifyProperty(x,\"a\",{value:undefined,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:false,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:false});" = false := by kernel_rfl
example : accepted "class Q{a=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true},{restore:true});" = false := by kernel_rfl
example : accepted "class Q{a=1;}const x=new Q();verifyProperty.call(null,x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=1;}const assert=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class INFINITY{a=1;}const x=new INFINITY();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Symbol{a=1;}const x=new Symbol();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Object{a=1;}const x=new Object();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Test262Error{a=1;}const x=new Test262Error();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=1;}const __String=new Q();verifyProperty(__String,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=01;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=1.0;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a='\\x31';}const x=new Q();verifyProperty(x,\"a\",{value:'1',enumerable:true,configurable:true,writable:true});_bad();" = false := by kernel_rfl
example : accepted "class Q{a=1;}const x=new Q();verifyProperty(x,\"a\",{value:1,enumerable:true,configurable:true,writable:true});throw 1;" = false := by kernel_rfl
example : accepted "class A{}const x=new A();assert.sameValue(x.m,undefined);" = false := by kernel_rfl
example : accepted "class A{m(){return\n 42;}}var x=new A();assert.sameValue(x.m(),42);verifyProperty(A.prototype,'m',{enumerable:false,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class A{m(){return /*\n*/ 1;}}var x=new A();assert.sameValue(x.m(),1);verifyProperty(A.prototype,'m',{enumerable:false,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class A{get a(){return 1;}}verifyProperty(A.prototype,'a',{value:1,enumerable:false,configurable:true,writable:true});" = false := by kernel_rfl
example : accepted "class Q{a=1;}// skip\u2028let x=new Q();verifyProperty(x,'a',{value:1,enumerable:true,configurable:true,writable:true});" = false := by kernel_rfl

end Tests
end JsProof.Test262.Classes.Fields
