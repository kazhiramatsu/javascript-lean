import Test262ClassStamp
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Stamp
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.Stamp.lexAll
#print axioms JsProof.Test262.Classes.Stamp.parse
#print axioms JsProof.Test262.Classes.Stamp.Program.check
#print axioms JsProof.Test262.Classes.Stamp.Program.run
#print axioms JsProof.Test262.Classes.Stamp.Program.valid
#print axioms JsProof.Test262.Classes.Stamp.Pass
#print axioms JsProof.Test262.Classes.Stamp.step
#print axioms JsProof.Test262.Classes.Stamp.Expr.read
#print axioms JsProof.Test262.Classes.Stamp.Test.run
#print axioms JsProof.Test262.Classes.Stamp.World.assign
#print axioms JsProof.Test262.Classes.Stamp.World.wrap
#print axioms JsProof.Test262.Classes.Stamp.Call.invoke
#print axioms JsProof.Test262.Classes.Stamp.fields
#print axioms JsProof.Test262.Classes.Stamp.construct
#print axioms JsProof.Test262.Classes.Stamp.installLayer
#print axioms JsProof.Test262.Classes.Stamp.trapRead
#print axioms JsProof.Test262.Classes.Stamp.trapLookup
#print axioms JsProof.Test262.Classes.Stamp.readData
#print axioms JsProof.Test262.Classes.Stamp.ErrorKind.accepts
#print axioms JsProof.Test262.Classes.Stamp.logMatches
#print axioms JsProof.Test262.Classes.Stamp.splitBind
#print axioms JsProof.Test262.Classes.Stamp.parsed
#print axioms JsProof.Test262.Classes.Stamp.selected
#print axioms JsProof.Test262.Classes.Stamp.receiver_unchanged
#print axioms JsProof.Test262.Classes.Stamp.private_lookup_unchanged
#print axioms JsProof.Test262.Classes.Stamp.private_only
#print axioms JsProof.Test262.Classes.Stamp.direct_get
#print axioms JsProof.Test262.Classes.Stamp.recorded
#print axioms JsProof.Test262.Classes.Stamp.declared
#print axioms JsProof.Test262.Classes.Stamp.repeated
#print axioms JsProof.Test262.Classes.Stamp.methods_first
#print axioms JsProof.Test262.Classes.Stamp.duplicate_method
#print axioms JsProof.Test262.Classes.Stamp.field_reinstall
#print axioms JsProof.Test262.Classes.Stamp.before_later_field
#print axioms JsProof.Test262.Classes.Stamp.abrupt_initializer
#print axioms JsProof.Test262.Classes.Stamp.helper_falls_through
#print axioms JsProof.Test262.Classes.Stamp.selects_override
#print axioms JsProof.Test262.Classes.Stamp.selects_fresh
#print axioms JsProof.Test262.Classes.Stamp.abrupt_base
#print axioms JsProof.Test262.Classes.Stamp.type_error_before_child
#print axioms JsProof.Test262.Classes.Stamp.after_super
#print axioms JsProof.Test262.Classes.Stamp.early_private_access
#print axioms JsProof.Test262.Classes.Stamp.constructed
#print axioms JsProof.Test262.Classes.Stamp.Constructed.derived
#print axioms JsProof.Test262.Classes.Stamp.assigned
#print axioms JsProof.Test262.Classes.Stamp.tried
#print axioms JsProof.Test262.Classes.Stamp.ErrorKind.accepts_iff
#print axioms JsProof.Test262.Classes.Stamp.ErrorKind.Caught.abrupt
#print axioms JsProof.Test262.Classes.Stamp.Tried.before_unreachable
#print axioms JsProof.Test262.Classes.Stamp.mapped_keys
#print axioms JsProof.Test262.Classes.Stamp.logMatches_iff
#print axioms JsProof.Test262.Classes.Stamp.passed
#print axioms JsProof.Test262.Classes.Stamp.completed
#print axioms JsProof.Test262.Classes.Stamp.Completes.at_cmd
#print axioms JsProof.Test262.Classes.Stamp.Completes.at_throws
#print axioms JsProof.Test262.Classes.Stamp.Completes.at_log
#print axioms JsProof.Test262.Classes.Stamp.Program.sound
#print axioms JsProof.Test262.Classes.Stamp.pass

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check p.logs)

-- Successful definitions and assertions.
example : accepted "class B{constructor(v){return v;}}class D extends B{#p=2;}const r={};new D(r);assert.throws(TypeError,function(){new D(r);});" = true := by kernel_rfl
example : accepted "class B{constructor(v){return v;}}class D extends B{#p=2;read(){return this.#p;}}const d=new D();assert.throws(TypeError,function(){new D(d);});assert.sameValue(d.read(),2);" = true := by kernel_rfl
example : accepted "class B{constructor(v){return v;}}class D extends B{get #x(){return 5;}set #x(q){}}const d=new D();assert.throws(TypeError,function(){new D(d);});" = true := by kernel_rfl
example : accepted "class B{constructor(v){return v;}}class D extends B{#m(){}constructor(v){super(v);}}const d=new D();assert.throws(TypeError,function(){new D(d);});" = true := by kernel_rfl
example : accepted "class B{constructor(v){return v;}}class A extends B{#x=2;}class C extends B{#x=3;y=this.#x;}let a=new A();new C(a);assert.sameValue(a.y,3);" = true := by kernel_rfl
example : accepted "class B{constructor(){this.go();}}class D extends B{go(){this.#x;}#x;}assert(D.prototype.hasOwnProperty('go'));assert.throws(TypeError,function(){new D();});" = true := by kernel_rfl
example : accepted "class B{constructor(){this.go();}}class D extends B{go(){this.#p=5;}set #p(v){}}assert.throws(TypeError,function(){new D();});" = true := by kernel_rfl
example : accepted "class C{foo=this.#p();#p(){return 42;}}let c=new C();assert.sameValue(c.foo,42);" = true := by kernel_rfl
example : accepted "class C{foo=this.#p;#p=6;}assert.throws(TypeError,function(){new C();});" = true := by kernel_rfl
example : accepted "class C{#p=6;foo=this.#p;}let c=new C();assert.sameValue(c.foo,6);" = true := by kernel_rfl
example : accepted "var value;class C{foo=1;constructor(){value=this.foo;}}new C();assert.sameValue(value,1);" = true := by kernel_rfl
example : accepted "function boom(){throw new Test262Error();}let sent=false;function mark(){sent=true;}class C{a=boom();b=mark();}assert.throws(Test262Error,function(){new C();});assert.sameValue(sent,false);" = true := by kernel_rfl
example : accepted "function boom(){throw new Test262Error();}let sent=false;function mark(){sent=true;}class C{a=mark();b=boom();}assert.throws(Test262Error,function(){new C();});assert.sameValue(sent,true);" = true := by kernel_rfl
example : accepted "function boom(){throw new Test262Error();}let sent=false;function mark(){sent=true;}assert.throws(Test262Error,function(){class C{static a=mark();static b=boom();}assert(false);});assert.sameValue(sent,true);" = true := by kernel_rfl
example : accepted "function boom(){throw new Test262Error();}let sent=false;function mark(){sent=true;}class C{a=mark();}let c=new C();assert.sameValue(c.a,undefined);assert.sameValue(sent,true);" = true := by kernel_rfl
example : accepted "class D{#x=4;read(){return this.#x;}}let d=new D();let p=new Proxy(d,{});assert.sameValue(d.read(),4);assert.throws(TypeError,function(){p.read();});" = true := by kernel_rfl
example : accepted "let trail=[];class B{constructor(){return new Proxy(this,{get:function(z,k){trail.push(k);return z[k];}});}}class D extends B{#x=4;read(){return this.#x;}}let d=new D();assert.sameValue(d.read(),4);assert.compareArray(trail,['read']);" = true := by kernel_rfl
example : accepted "let trail=[];class B{constructor(){return new Proxy(this,{get:function(z,k){trail.push(k);return z[k];}});}}class D extends B{get #x(){return 12;}read(){return this.#x;}}let d=new D();assert.sameValue(d.read(),12);assert.sameValue(d.read(),12);assert.compareArray(trail,['read','read']);" = true := by kernel_rfl
example : accepted "let trail=[];class B{constructor(){return new Proxy(this,{get:function(z,k){trail.push(k);return z[k];}});}}class D extends B{#f(){return 7;}run(){return this.#f();}}let d=new D();let v=d.run();assert.sameValue(v,7);assert.compareArray(trail,['run']);" = true := by kernel_rfl
example : accepted "let trail=[];class B{constructor(){return new Proxy(this,{get:function(z,k){trail.push(k);return z[k];}});}}class D extends B{#x;go(){return this.#x();}}let d=new D();assert.throws(TypeError,function(){d.go();});assert.compareArray(trail,['go']);" = true := by kernel_rfl
example : accepted "var C=class{static #x=6;static read(){return this.#x;}};let p=new Proxy(C,{});assert.sameValue(C.read(),6);assert.throws(TypeError,function(){p.read();});" = true := by kernel_rfl
example : accepted "class A{static #x=8;static read(){return this.#x;}}class B extends A{}assert.throws(TypeError,function(){B.read();});" = true := by kernel_rfl
example : accepted "class C{#x=2;write(){return this.#x=8;}read(){return this.#x;}}var c=new C();assert.sameValue(c.write(),8);assert.sameValue(c.read(),8);" = true := by kernel_rfl
example : accepted "class X{set #s(v){}read(){return this.#s;}}let x=new X();assert.throws(TypeError,function(){x.read();});" = true := by kernel_rfl
example : accepted "class X{#s(){}write(){return this.#s=0;}}let x=new X();assert.throws(TypeError,function(){x.write();});" = true := by kernel_rfl
example : accepted "class C{\\u{6F};}var c=new C();c.o=6;assert.sameValue(c.\\u{6F},6);" = true := by kernel_rfl
example : accepted "class C{\\u2118=2;z\\u200Cx=3;}const c=new C();assert.sameValue(c.℘,2);assert.sameValue(c.z‌x,3);" = true := by kernel_rfl
example : accepted "class C{#v=1;read(){return this.#v;}}var c=new C();assert.sameValue(c.read(),1);" = true := by kernel_rfl
example : accepted "class C{#p=1;read(){return this.#p;}}let c=new C();let x=c.read();assert.sameValue(x,1);" = true := by kernel_rfl
example : accepted "class C{#x=5;static #q;static read(){return this.#q;}}assert.sameValue(C.read(),undefined);" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "class B{constructor(v){return v;}}class D extends B{#f=3;}let a=new D();assert.throws(TypeError,function(){new D();});" = false := by kernel_rfl
example : accepted "class B{constructor(v){return v;}}class D extends B{#f=3;constructor(x){super();}}let a=new D();assert.throws(TypeError,function(){new D(a);});" = false := by kernel_rfl
example : accepted "class B{constructor(v){return v;}}class D extends B{#p=3;}class E extends B{#p=2;}let d=new D();assert.throws(TypeError,function(){new E(d);});" = false := by kernel_rfl
example : accepted "class C{#x=3;y=this.#x;}assert.throws(TypeError,function(){new C();});" = false := by kernel_rfl
example : accepted "class C{y=this.#x();#x(){return 4;}}assert.throws(TypeError,function(){new C();});" = false := by kernel_rfl
example : accepted "class D{#x=4;read(){return this.#x;}}let d=new D();let p=new Proxy(d,{});assert.throws(TypeError,function(){d.read();});" = false := by kernel_rfl
example : accepted "class D{#x=4;read(){return this.#x;}}let d=new D();let p=new Proxy(d,{});assert.throws(Test262Error,function(){p.read();});" = false := by kernel_rfl
example : accepted "let trail=[];class B{constructor(){return new Proxy(this,{get:function(z,k){trail.push(k);return z[k];}});}}class D extends B{#x=4;read(){return this.#x;}}let d=new D();assert.sameValue(d.read(),4);assert.compareArray(trail,['read','#x']);" = false := by kernel_rfl
example : accepted "let trail=[];class B{constructor(){return new Proxy(this,{get:function(z,k){trail.push(k);return z[k];}});}}class D extends B{#x=4;read(){return this.#x;}}let d=new D();assert.sameValue(d.read(),4);assert.compareArray(trail,[]);" = false := by kernel_rfl
example : accepted "let trail=[];class B{constructor(){return new Proxy(this,{get:function(z,k){trail.push(k);return z[k];}});}}class D extends B{#x=4;read(){return this.#x;}}let d=new D();assert.throws(TypeError,function(){d.read();});assert.compareArray(trail,['read']);" = false := by kernel_rfl
example : accepted "function boom(){throw new Test262Error();}let sent=false;function mark(){sent=true;}class C{a=boom();b=mark();}assert.throws(Test262Error,function(){new C();});assert.sameValue(sent,true);" = false := by kernel_rfl
example : accepted "function boom(){throw new Test262Error();}let sent=false;function mark(){sent=true;}class C{a=mark();b=boom();}assert.throws(Test262Error,function(){new C();});assert.sameValue(sent,false);" = false := by kernel_rfl
example : accepted "function boom(){throw new Test262Error();}let sent=false;function mark(){sent=true;}class C{a=boom();}assert.throws(TypeError,function(){new C();});" = false := by kernel_rfl
example : accepted "var value;class A{a=3;constructor(){value=this.a;}}class B extends A{a=7;}new B();assert.sameValue(value,7);" = false := by kernel_rfl
example : accepted "class C{set #x(v){}f(){return this.#x=2;}}let c=new C();assert.sameValue(c.f(),undefined);" = false := by kernel_rfl
example : accepted "class C{#x=5;}assert(C.prototype.hasOwnProperty('x'));" = false := by kernel_rfl
example : accepted "class C{#x;f(){return this.#x;}}let c=new C();assert.sameValue(c.f(),null);" = false := by kernel_rfl
example : accepted "class C{\\u{6F};}var c=new C();c.o=6;assert.sameValue(c.\\u{6F},undefined);" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted "class A{#x;#x;}assert(A.prototype.hasOwnProperty('constructor'));" = false := by kernel_rfl
example : accepted "class A{static #x;#x;}assert(A.prototype.hasOwnProperty('constructor'));" = false := by kernel_rfl
example : accepted "class A{static get #x(){}set #x(v){}}assert(A.prototype.hasOwnProperty('constructor'));" = false := by kernel_rfl
example : accepted "class A{get #x(v){}}assert(A.prototype.hasOwnProperty('constructor'));" = false := by kernel_rfl
example : accepted "class A{set #x(){}}assert(A.prototype.hasOwnProperty('constructor'));" = false := by kernel_rfl
example : accepted "class A{#constructor;}assert(A.prototype.hasOwnProperty('constructor'));" = false := by kernel_rfl
example : accepted "class A{static prototype=1;}assert(A.prototype.hasOwnProperty('constructor'));" = false := by kernel_rfl
example : accepted "class A{constructor(){}constructor(){}}assert(A.prototype.hasOwnProperty('constructor'));" = false := by kernel_rfl
example : accepted "class A{f(){return this.#x;}}assert(A.prototype.hasOwnProperty('f'));" = false := by kernel_rfl
example : accepted "class A{f(arguments){}}assert(A.prototype.hasOwnProperty('f'));" = false := by kernel_rfl
example : accepted "class A{}class A{}assert(A.prototype.hasOwnProperty('constructor'));" = false := by kernel_rfl
example : accepted "function f(){throw\nnew Test262Error();}class A{y=f();}assert.throws(Test262Error,function(){new A();});" = false := by kernel_rfl
example : accepted "class A{constructor(){super();}}assert(A.prototype.hasOwnProperty('constructor'));" = false := by kernel_rfl
example : accepted "class A{foo=01;}let a=new A();assert.sameValue(a.foo,1);" = false := by kernel_rfl
example : accepted "class A{\\u200C=2;}let a=new A();assert.sameValue(a.\\u200C,2);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted "function boom(){throw new Test262Error();}let sent=false;function mark(){sent=true;}assert.throws(Test262Error,function(){class A{static x=1;}assert(false);});" = false := by kernel_rfl
example : accepted "class A{f(){return\n42;}}let a=new A();assert.sameValue(a.f(),42);" = false := by kernel_rfl
example : accepted "class B{constructor(v){return\nv;}}class D extends B{#x=2;}let d=new D();assert.throws(TypeError,function(){new D(d);});" = false := by kernel_rfl
example : accepted "class D{#x;f(){return this.#x;}}let d=new D();let p=new Proxy(d,{get(){return 1;}});assert.throws(TypeError,function(){p.f();});" = false := by kernel_rfl
example : accepted "class A{#x=1;read(){return this.#x;}}assert.throws(TypeError,function(){missing.read();});" = false := by kernel_rfl
example : accepted "class A{}assert.throws(TypeError,function(){new Z();});" = false := by kernel_rfl
example : accepted "var undefined=2;class A{x=undefined;}let a=new A();assert.sameValue(a.x,undefined);" = false := by kernel_rfl
example : accepted "class A{eval=3;}let a=new A();assert.sameValue(a.eval,3);" = false := by kernel_rfl
example : accepted "class B{constructor(v){return v;}}class C extends B{}class D extends C{}let d=new D();assert.sameValue(d.x,undefined);" = false := by kernel_rfl
example : accepted "class B{constructor(v){return v;}}class D extends B{#x;}let d=new D();assert.throws(TypeError,function(){var d=new D(d);});" = false := by kernel_rfl
example : accepted "let trail=[];class B{constructor(){return new Proxy(this,{get:function(z,k){trail.push(k);return z.a;}});}}class D extends B{}assert.compareArray(trail,[]);" = false := by kernel_rfl
example : accepted "let trail=[];class B{constructor(){return new Proxy(this,{get:function(z,trail){trail.push(k);return z[k];}});}}class D extends B{}assert.compareArray(trail,[]);" = false := by kernel_rfl
example : accepted "let trail=[];class B{constructor(){return new Proxy(this,{get:function(z,k){trail.push(k);return\nz[k];}});}}class D extends B{}assert.compareArray(trail,[]);" = false := by kernel_rfl
example : accepted "let trail=!*;class A{}assert.compareArray(trail,!*);" = false := by kernel_rfl
example : accepted "let trail=[];class A{}assert.compareArray(trail,!*);" = false := by kernel_rfl
example : accepted "class A{x=1;}let a=new A();" = false := by kernel_rfl
example : accepted "class A{y=1;}let a=new A();assert.sameValue(a.y,1);sideEffect();" = false := by kernel_rfl

def acceptedWith (helpers : Bool) (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check helpers)

example : acceptedWith true "class B{constructor(v){return v;}}class D extends B{#p=2;}const r={};new D(r);assert.throws(TypeError,function(){new D(r);});" = false := by kernel_rfl
example : acceptedWith false "let trail=[];class B{constructor(){return new Proxy(this,{get:function(z,k){trail.push(k);return z[k];}});}}class D extends B{#x=4;read(){return this.#x;}}let d=new D();assert.sameValue(d.read(),4);assert.compareArray(trail,['read']);" = false := by kernel_rfl

end Tests
end JsProof.Test262.Classes.Stamp
