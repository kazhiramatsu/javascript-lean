import Test262ClassReturnFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Derived
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.Derived.Program.check
#print axioms JsProof.Test262.Classes.Derived.Program.run
#print axioms JsProof.Test262.Classes.Derived.Pass
#print axioms JsProof.Test262.Classes.Derived.Program.Success
#print axioms JsProof.Test262.Classes.Derived.parse
#print axioms JsProof.Test262.Classes.Derived.lexAll
#print axioms JsProof.Test262.Classes.Derived.finish
#print axioms JsProof.Test262.Classes.Derived.Constructed
#print axioms JsProof.Test262.Classes.Derived.Started
#print axioms JsProof.Test262.Classes.Derived.Reaches
#print axioms JsProof.Test262.Classes.Derived.scanned
#print axioms JsProof.Test262.Classes.Derived.splitBind
#print axioms JsProof.Test262.Classes.Derived.State.compared
#print axioms JsProof.Test262.Classes.Derived.State.matched
#print axioms JsProof.Test262.Classes.Derived.base_runs
#print axioms JsProof.Test262.Classes.Derived.second_fails
#print axioms JsProof.Test262.Classes.Derived.super_after_base
#print axioms JsProof.Test262.Classes.Derived.null_super
#print axioms JsProof.Test262.Classes.Derived.reaches
#print axioms JsProof.Test262.Classes.Derived.returns_bypass_catch
#print axioms JsProof.Test262.Classes.Derived.finally_returns
#print axioms JsProof.Test262.Classes.Derived.close_raised
#print axioms JsProof.Test262.Classes.Derived.close_prior
#print axioms JsProof.Test262.Classes.Derived.close_normal
#print axioms JsProof.Test262.Classes.Derived.outside_realm
#print axioms JsProof.Test262.Classes.Derived.constructed
#print axioms JsProof.Test262.Classes.Derived.started
#print axioms JsProof.Test262.Classes.Derived.object_overrides
#print axioms JsProof.Test262.Classes.Derived.bad_primitive
#print axioms JsProof.Test262.Classes.Derived.symbol_rejected
#print axioms JsProof.Test262.Classes.Derived.no_binding
#print axioms JsProof.Test262.Classes.Derived.bound
#print axioms JsProof.Test262.Classes.Derived.State.instance_path
#print axioms JsProof.Test262.Classes.Derived.verified
#print axioms JsProof.Test262.Classes.Derived.Verified.effects
#print axioms JsProof.Test262.Classes.Derived.Program.success
#print axioms JsProof.Test262.Classes.Derived.pass
#print axioms JsProof.Test262.Classes.Derived.State.increment_self
#print axioms JsProof.Test262.Classes.Derived.base_self
#print axioms JsProof.Test262.Classes.Derived.double_super
#print axioms JsProof.Test262.Classes.Derived.iterator_error
#print axioms JsProof.Test262.Classes.Derived.missing_before_entry
#print axioms JsProof.Test262.Classes.Derived.finally_binds
#print axioms JsProof.Test262.Classes.Derived.primitive_before_receiver
#print axioms JsProof.Test262.Classes.Derived.cleanup_error

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "class F extends null{constructor(){}}assert.throws(ReferenceError,function(){new Q();});" = true := by kernel_rfl
example : accepted "class F extends null{constructor(){}}assert.throws(ReferenceError,function(){new F();});" = true := by kernel_rfl
example : accepted "class D extends null{constructor(){return {};}}var r=new D();assert.sameValue(typeof r,'object');assert.sameValue(r instanceof D,false);" = true := by kernel_rfl
example : accepted "class D extends class {}{constructor(){return this;}}assert.throws(ReferenceError,function(){new D();});" = true := by kernel_rfl
example : accepted "class D extends class {}{constructor(){return 4;}}assert.throws(TypeError,function(){new D();});" = true := by kernel_rfl
example : accepted "class D extends class {}{constructor(){try{return;}finally{super();}}}var r=new D();assert.sameValue(r instanceof D,true);" = true := by kernel_rfl
example : accepted "class D extends class {}{constructor(){try{return 1;}finally{return {};}}}var r=new D();assert.sameValue(Object.getPrototypeOf(r),Object.prototype);" = true := by kernel_rfl
example : accepted "class D extends class {}{constructor(){try{throw null;}catch(err){return;}finally{super();}}}var r=new D();assert.sameValue(r.constructor,D);" = true := by kernel_rfl
example : accepted "var n=0;var m=0;class B{constructor(){this.prop=4;n++;}}var D=class extends B{field=++m;constructor(){super();assert.throws(ReferenceError,()=>super());}};var r=new D();assert.sameValue(r.field,1);assert.sameValue(n,2);assert.sameValue(m,1);" = true := by kernel_rfl
example : accepted "var n=0;var m=0;class B{constructor(){this.prop=4;n++;}}var D=class extends B{field=++m;constructor(){try{super();super();}catch(e){return this;}}};var r=new D();assert.sameValue(r.field,1);assert.sameValue(n,2);assert.sameValue(m,1);" = true := by kernel_rfl
example : accepted "var n=0;var m=0;class B{constructor(){this.prop=4;n++;}}var D=class extends B{field=++m;constructor(){super();return {};}};var r=new D();assert.sameValue(n,1);assert.sameValue(m,1);assert.sameValue(r.prop,undefined);" = true := by kernel_rfl
example : accepted "var n=0;var m=0;class B{constructor(){this.prop=4;n++;}}var D=class extends B{field=++m;constructor(){try{return Symbol();}catch(e){super();}}};assert.throws(TypeError,function(){new D();});assert.sameValue(n,0);" = true := by kernel_rfl
example : accepted "var n=0;var m=0;class B{constructor(){this.prop=4;n++;}}var D=class extends B{field=++m;constructor(){try{super();return 0;}finally{super();}}};assert.throws(ReferenceError,function(){new D();});assert.sameValue(n,2);assert.sameValue(m,1);" = true := by kernel_rfl
example : accepted "var e=new Test262Error();var xs={[Symbol.iterator](){return this;},next(){return {done:false};},return(){throw e;},};class D extends class {}{constructor(){for(var x of xs){return 1;}}}assert.throws(Test262Error,function(){new D();});" = true := by kernel_rfl
example : accepted "var e=new Test262Error();var xs={[Symbol.iterator](){return this;},next(){return {done:false};},return(){throw e;},};class D extends class {}{constructor(){for(var x of xs){return this;}}}assert.throws(ReferenceError,function(){new D();});" = true := by kernel_rfl
example : accepted "var e=new Test262Error();var xs={[Symbol.iterator](){return this;},next(){return {done:false};},return(){this.f();return {done:true};},};class D extends class {}{constructor(){xs.f=()=>super();for(var k of xs){return;}}}var r=new D();assert.sameValue(r.constructor,D);" = true := by kernel_rfl
example : accepted "class D extends null {}assert.sameValue(Object.getPrototypeOf(D.prototype),null);assert.sameValue(Object.getPrototypeOf(D),Function.prototype);" = true := by kernel_rfl
example : accepted "var dst;class D extends null{constructor(){return dst={};}}var r=new D();assert.sameValue(r,dst);assert.sameValue(r.constructor,Object);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "class F extends null{constructor(){}}assert.throws(TypeError,function(){new Q();});" = false := by kernel_rfl
example : accepted "class D extends null{constructor(){super();}}assert.throws(ReferenceError,function(){new D();});" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){return undefined;}}assert.throws(TypeError,function(){new D();});" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){return true;}}assert.throws(ReferenceError,function(){new D();});" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){return {};}}assert.throws(ReferenceError,function(){new D();});" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){try{return 1;}catch(e){return {};}}}assert.throws(ReferenceError,function(){new D();});" = false := by kernel_rfl
example : accepted "var n=0;var m=0;class B{constructor(){this.prop=4;n++;}}var D=class extends B{field=++m;constructor(){super();assert.throws(ReferenceError,()=>super());}};var r=new D();assert.sameValue(n,1);" = false := by kernel_rfl
example : accepted "var n=0;var m=0;class B{constructor(){this.prop=4;n++;}}var D=class extends B{field=++m;constructor(){try{super();super();}catch(e){return this;}}};var r=new D();assert.sameValue(m,2);" = false := by kernel_rfl
example : accepted "var n=0;var m=0;class B{constructor(){this.prop=4;n++;}}var D=class extends B{field=++m;constructor(){super();return {};}};var r=new D();assert.sameValue(r instanceof B,true);" = false := by kernel_rfl
example : accepted "var n=0;var m=0;class B{constructor(){this.prop=4;n++;}}var D=class extends B{field=++m;constructor(){super();return;}};var r=new D();assert.sameValue(r.prop,undefined);" = false := by kernel_rfl
example : accepted "var e=new Test262Error();var xs={[Symbol.iterator](){return this;},next(){return {done:false};},return(){throw e;},};class D extends class {}{constructor(){for(var x of xs){return 1;}}}assert.throws(TypeError,function(){new D();});" = false := by kernel_rfl
example : accepted "var e=new Test262Error();var xs={[Symbol.iterator](){return this;},next(){return {done:false};},return(){throw e;},};class D extends class {}{constructor(){for(var x of xs){return this;}}}assert.throws(Test262Error,function(){new D();});" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "class D extends class {}{constructor(){throw\nnull;}}assert.throws(ReferenceError,function(){new D();});" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){throw/*\n*/null;}}assert.throws(ReferenceError,function(){new D();});" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){var f=()\n=>super();return {};}}var r=new D();" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){var f=()/*\u2028*/=>super();return {};}}var r=new D();" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){try{return;}}}var r=new D();" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){++arguments;return {};}}var r=new D();" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){try{return;}catch(eval){return {};}}}var r=new D();" = false := by kernel_rfl
example : accepted "class D extends D{constructor(){super();}}class D extends class {}{constructor(){}}var r=new D();" = false := by kernel_rfl
example : accepted "var n=0;class D extends class {}{constructor(){n\n++;super();}}var r=new D();" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "class D extends class {}{constructor(){return\n{};}}var r=new D();" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){return/*\n*/{};}}var r=new D();" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){return /* */this;}}var r=new D();" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){return 1.5;}}assert.throws(TypeError,function(){new D();});" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){return 1n;}}assert.throws(TypeError,function(){new D();});" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){super();}}var r=new D();assert.sameValue(r.constructor.name,'D');" = false := by kernel_rfl
example : accepted "class D extends Object{constructor(){return {};}}var r=new D();" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){var f=()=>super();try{throw null;}catch(f){f();}}}assert.throws(TypeError,function(){new D();});" = false := by kernel_rfl
example : accepted "var n=0;class D extends class {}{constructor(){var n=()=>super();n();}}var r=new D();" = false := by kernel_rfl
example : accepted "var n=0;class D extends class {}{constructor(){try{throw null;}catch(n){n++;}}}assert.throws(ReferenceError,function(){new D();});" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){return {};}}assert.throws(TypeError,function(){new Object();});" = false := by kernel_rfl
example : accepted "var e=new Test262Error();var xs={[Symbol.iterator](){return this;},next(){return {done:false};},return(){this.next();return {done:true};},};class D extends class {}{constructor(){xs.next=()=>super();for(var k of xs){return;}}}var r=new D();" = false := by kernel_rfl
example : accepted "var e=new Test262Error();var xs={[Symbol.iterator](){return this;},next(){return {done:false};},return(){throw e;},};class D extends class {}{constructor(){for(var xs of xs){return 1;}}}assert.throws(TypeError,function(){new D();});" = false := by kernel_rfl
example : accepted "class D extends class {}{constructor(){super();}}var r=new D();assert.sameValue(1,1);other();" = false := by kernel_rfl

def trace (body : String) : Option (List Event) := do
  let .ok ts := lexAll body | none
  let p ← parse ts
  return (← p.run).events

theorem missing : trace
    "class F extends null{constructor(){}}assert.throws(ReferenceError,function(){new Q();});" =
    some [.throws .reference (.absent "Q")] := by kernel_rfl
#print axioms JsProof.Test262.Classes.Derived.Tests.missing

theorem unbound : trace
    "class F extends null{constructor(){}}assert.throws(ReferenceError,function(){new F();});" =
    some [.enter,.throws .reference .uninitialized] := by kernel_rfl
#print axioms JsProof.Test262.Classes.Derived.Tests.unbound

theorem numericReturn : trace
    "class D extends class {}{constructor(){return 4;}}assert.throws(TypeError,function(){new D();});" =
    some [.enter,.returns,.throws .typeError .primitive] := by kernel_rfl
#print axioms JsProof.Test262.Classes.Derived.Tests.numericReturn

theorem double : trace
    "var n=0;var m=0;class B{constructor(){this.prop=4;n++;}}var D=class extends B{field=++m;constructor(){super();assert.throws(ReferenceError,()=>super());}};var r=new D();assert.sameValue(r.field,1);assert.sameValue(n,2);assert.sameValue(m,1);" =
    some [.enter,.superCall,.base,.writeProp 4,.increment "n" 1,.increment "m" 1,.field 1,
    .superCall,.base,.writeProp 4,.increment "n" 2,.throws .reference .repeated,
    .same (numeric 1) (numeric 1),.same (numeric 2) (numeric 2),.same (numeric 1) (numeric 1)] := by kernel_rfl
#print axioms JsProof.Test262.Classes.Derived.Tests.double

theorem returnRead : trace
    "var e=new Test262Error();var xs={[Symbol.iterator](){return this;},next(){return {done:false};},return(){throw e;},};class D extends class {}{constructor(){for(var x of xs){return this;}}}assert.throws(ReferenceError,function(){new D();});" =
    some [.enter,.iterator,.next,.returns,.readThis,.close,.throwError,.throws .reference .readThis] := by kernel_rfl
#print axioms JsProof.Test262.Classes.Derived.Tests.returnRead
end Tests
end JsProof.Test262.Classes.Derived
