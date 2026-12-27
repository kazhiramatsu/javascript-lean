import Test262ClassFreshFacts
import Test262Reflexivity

/- The source checks below use only independent synthetic Scripts. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.Fresh
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.Classes.Fresh.lexAll
#print axioms JsProof.Test262.Classes.Fresh.parse
#print axioms JsProof.Test262.Classes.Fresh.Program.check
#print axioms JsProof.Test262.Classes.Fresh.Program.run
#print axioms JsProof.Test262.Classes.Fresh.Program.valid
#print axioms JsProof.Test262.Classes.Fresh.Pass
#print axioms JsProof.Test262.Classes.Fresh.step
#print axioms JsProof.Test262.Classes.Fresh.Expr.eval
#print axioms JsProof.Test262.Classes.Fresh.Call.select
#print axioms JsProof.Test262.Classes.Fresh.Call.invoke
#print axioms JsProof.Test262.Classes.Fresh.Closure.publicCall
#print axioms JsProof.Test262.Classes.Fresh.applyFn
#print axioms JsProof.Test262.Classes.Fresh.readPrivate
#print axioms JsProof.Test262.Classes.Fresh.runBody
#print axioms JsProof.Test262.Classes.Fresh.superCall
#print axioms JsProof.Test262.Classes.Fresh.Request.execute
#print axioms JsProof.Test262.Classes.Fresh.evaluate
#print axioms JsProof.Test262.Classes.Fresh.build
#print axioms JsProof.Test262.Classes.Fresh.Factory.invoke
#print axioms JsProof.Test262.Classes.Fresh.innerClass
#print axioms JsProof.Test262.Classes.Fresh.World.method
#print axioms JsProof.Test262.Classes.Fresh.create
#print axioms JsProof.Test262.Classes.Fresh.installItems
#print axioms JsProof.Test262.Classes.Fresh.register
#print axioms JsProof.Test262.Classes.Fresh.splitBind
#print axioms JsProof.Test262.Classes.Fresh.observable
#print axioms JsProof.Test262.Classes.Fresh.parsed
#print axioms JsProof.Test262.Classes.Fresh.method_name
#print axioms JsProof.Test262.Classes.Fresh.method_length
#print axioms JsProof.Test262.Classes.Fresh.new_method
#print axioms JsProof.Test262.Classes.Fresh.linked
#print axioms JsProof.Test262.Classes.Fresh.lexical
#print axioms JsProof.Test262.Classes.Fresh.evaluated
#print axioms JsProof.Test262.Classes.Fresh.reevaluated
#print axioms JsProof.Test262.Classes.Fresh.created
#print axioms JsProof.Test262.Classes.Fresh.inner_scope
#print axioms JsProof.Test262.Classes.Fresh.inner_not_inherited
#print axioms JsProof.Test262.Classes.Fresh.factory_class
#print axioms JsProof.Test262.Classes.Fresh.factory_instance
#print axioms JsProof.Test262.Classes.Fresh.factory_twice
#print axioms JsProof.Test262.Classes.Fresh.stored
#print axioms JsProof.Test262.Classes.Fresh.super_home
#print axioms JsProof.Test262.Classes.Fresh.writes_receiver
#print axioms JsProof.Test262.Classes.Fresh.method_identity
#print axioms JsProof.Test262.Classes.Fresh.rebinds_after_check
#print axioms JsProof.Test262.Classes.Fresh.shared_method
#print axioms JsProof.Test262.Classes.Fresh.distinct_methods
#print axioms JsProof.Test262.Classes.Fresh.prepared
#print axioms JsProof.Test262.Classes.Fresh.Prepared.nearest
#print axioms JsProof.Test262.Classes.Fresh.Prepared.captured
#print axioms JsProof.Test262.Classes.Fresh.Prepared.rebound
#print axioms JsProof.Test262.Classes.Fresh.no_fallback
#print axioms JsProof.Test262.Classes.Fresh.no_getter
#print axioms JsProof.Test262.Classes.Fresh.no_setter
#print axioms JsProof.Test262.Classes.Fresh.method_immutable
#print axioms JsProof.Test262.Classes.Fresh.executed
#print axioms JsProof.Test262.Classes.Fresh.brand_error
#print axioms JsProof.Test262.Classes.Fresh.selected
#print axioms JsProof.Test262.Classes.Fresh.Selected.direct
#print axioms JsProof.Test262.Classes.Fresh.Selected.receiver
#print axioms JsProof.Test262.Classes.Fresh.failed_first
#print axioms JsProof.Test262.Classes.Fresh.invoked
#print axioms JsProof.Test262.Classes.Fresh.method_result
#print axioms JsProof.Test262.Classes.Fresh.Compared.primitive
#print axioms JsProof.Test262.Classes.Fresh.Compared.identity
#print axioms JsProof.Test262.Classes.Fresh.Compared.different
#print axioms JsProof.Test262.Classes.Fresh.passed
#print axioms JsProof.Test262.Classes.Fresh.completed
#print axioms JsProof.Test262.Classes.Fresh.Completes.at_cmd
#print axioms JsProof.Test262.Classes.Fresh.Completes.at_throws
#print axioms JsProof.Test262.Classes.Fresh.Completes.at_compare
#print axioms JsProof.Test262.Classes.Fresh.Program.sound
#print axioms JsProof.Test262.Classes.Fresh.pass
#print axioms JsProof.Test262.Classes.Fresh.current_owner
#print axioms JsProof.Test262.Classes.Fresh.owner_separation
#print axioms JsProof.Test262.Classes.Fresh.no_reuse
#print axioms JsProof.Test262.Classes.Fresh.first_receiver
#print axioms JsProof.Test262.Classes.Fresh.factory_bound_twice
#print axioms JsProof.Test262.Classes.Fresh.field_write
#print axioms JsProof.Test262.Classes.Fresh.unaffected

namespace Tests

def accepted (body : String) : Bool :=
  match lexAll body with
  | .error _ => false
  | .ok ts => (parse ts).any (fun p => p.check)

-- Successful definitions and assertions.
example : accepted "class A{#m(a,b){return 9;}key(){return this.#m;}}let a=new A();let b=new A();assert.sameValue(a.key(),b.key());" = true := by kernel_rfl
example : accepted "class A{#m(a,b){return 9;}key(){return this.#m;}}let a=new A();let b=new A();assert.sameValue(a.key().name,'#m');assert.sameValue(b.key().length,2);" = true := by kernel_rfl
example : accepted "function build(){return class{#m(){return 2;}key(){return this.#m;}go(){return this.#m();}}}var C1=build();var C2=build();var a=new C1();var b=new C2();assert.notSameValue(a.key(),b.key());" = true := by kernel_rfl
example : accepted "function build(){return class{#m(){return 2;}key(){return this.#m;}go(){return this.#m();}}}var C1=build();var C2=build();var a=new C1();var b=new C2();assert.throws(TypeError,function(){a.go.call(b);});assert.sameValue(a.go(),2);" = true := by kernel_rfl
example : accepted "function build(){return class{#m(){return 2;}key(){return this.#m;}go(){return this.#m();}}}var C1=build();var C2=build();var a=new C1();var b=new C2();let d=new C1();assert.sameValue(a.key(),d.key());assert.notSameValue(C1,C2);" = true := by kernel_rfl
example : accepted "let make=function(){class A{#f=5;see(o){return o.#f;}}return new A();};let a=make();let b=make();assert.sameValue(a.see(a),5);assert.throws(TypeError,function(){b.see(a);});" = true := by kernel_rfl
example : accepted "class Outer{#n=4;child(){var box=this;return class extends Outer{value(){return box.#n;}}} read(){return this.#n;}} let a=new Outer();let Inner=a.child();let b=new Inner();assert.sameValue(b.value(),4);" = true := by kernel_rfl
example : accepted "class Outer{#n=4;child(){var box=this;return class extends Outer{#n=7;value(){return box.#n;}}} read(){return this.#n;}} let a=new Outer();let Inner=a.child();let b=new Inner();assert.throws(TypeError,function(){b.value();});" = true := by kernel_rfl
example : accepted "class Outer{#n=4;child(){var box=this;return class extends Outer{#n=7;value(){return this.#n;}}} read(){return this.#n;}} let a=new Outer();let Inner=a.child();let b=new Inner();assert.sameValue(b.value(),7);assert.sameValue(b.read(),4);" = true := by kernel_rfl
example : accepted "class Outer{#n=4;child(){var box=this;return class extends Outer{change(){this.#n=2;}}} read(){return this.#n;}} let a=new Outer();let Inner=a.child();let b=new Inner();b.change();assert.sameValue(b.read(),2);assert.sameValue(a.read(),4);" = true := by kernel_rfl
example : accepted "class Outer{#n=4;child(){var box=this;return class extends Outer{change(){box.#n=2;}}} read(){return this.#n;}} let a=new Outer();let Inner=a.child();let b=new Inner();b.change();assert.sameValue(b.read(),4);assert.sameValue(a.read(),2);" = true := by kernel_rfl
example : accepted "class Outer{#n=4;child(){var box=this;return class {read(){return this.#n;}}} read(){return this.#n;}} let a=new Outer();let Inner=a.child();let b=new Inner();assert.throws(TypeError,function(){b.read();});" = true := by kernel_rfl
example : accepted "class Outer{#n=4;child(){var box=this;return class {read(){return box.#n;}}} read(){return this.#n;}} let a=new Outer();let Inner=a.child();let b=new Inner();assert.sameValue(b.read(),4);" = true := by kernel_rfl
example : accepted "var A=class{#v=8;read(){return this.#v;}};let a=new A();let b=new A();assert.sameValue(a.read.call(b),8);" = true := by kernel_rfl
example : accepted "let build=function(){class C{#x(){}id(){return this.#x;}}let c=new C();return c;};let c=build();let d=build();assert.notSameValue(c.id(),d.id());" = true := by kernel_rfl
example : accepted "class S{set #s(v){this.saved=v;}setBase(v){this.#s=v;}}class C extends S{set #s(v){this.other=v;}setChild(v){return this.#s=v;}}let c=new C();let s=new S();c.setBase(1);assert.sameValue(c.setChild(2),2);assert.sameValue(c.saved,1);assert.sameValue(c.other,2);" = true := by kernel_rfl
example : accepted "class S{set #s(v){this.saved=v;}setBase(v){this.#s=v;}}class C extends S{set #s(v){this.other=v;}setChild(v){return this.#s=v;}}let c=new C();let s=new S();assert.throws(TypeError,function(){c.setChild.call(s,7);});assert.sameValue(s.other,undefined);" = true := by kernel_rfl
example : accepted "class A{get #x(){return 9;}}class B extends A{set #x(v){throw new Test262Error();}f(){return this.#x;}}let b=new B();assert.throws(TypeError,function(){b.f();});" = true := by kernel_rfl
example : accepted " class A{#m(){}put(){this.#m=3;}}let a=new A();assert.throws(TypeError,function(){a.put();});" = true := by kernel_rfl
example : accepted " class A{get #f(){throw new Test262Error();}write(){this.#f=true;}}let a=new A();assert.throws(TypeError,function(){a.write();});" = true := by kernel_rfl
example : accepted " class A{get #x(){return 1;}Inner=class{set #x(v){throw new Test262Error();}read(){return this.#x;}}}let a=new A();let i=new a.Inner();assert.throws(TypeError,function(){i.read();});" = true := by kernel_rfl
example : accepted " class A{Inner=class{#a(){}key(){return this.#a;}}}let a=new A();let b=new A();let c=new a.Inner();let d=new b.Inner();assert.notSameValue(c.key(),d.key());" = true := by kernel_rfl
example : accepted " class A{Inner=class{#a(){}key(){return this.#a;}}}let a=new A();let c=new a.Inner();let d=new a.Inner();assert.sameValue(c.key(),d.key());" = true := by kernel_rfl
example : accepted "class X{#k(){return this.tag;}id(){return this.#k;}}let x=new X();let z={tag:4};assert.sameValue(x.id().call(z),4);" = true := by kernel_rfl
example : accepted "class S{go(){return 3;}}class A extends S{#call(){return super.go();}f(o){return this.#call.call(o);}}let a=new A();let p={};assert.sameValue(a.f(p),3);" = true := by kernel_rfl
example : accepted " class S{go(x){return x;}}class A extends S{set #val(x){this.saved=super.go(x);}f(){return this.#val=4;}}let a=new A();assert.sameValue(a.f(),4);assert.sameValue(a.saved,4);" = true := by kernel_rfl
example : accepted "class A{static #go(){return 7;}f(){return this.#go();}}let a=new A();assert.sameValue(a.f.call(A),7);assert.throws(TypeError,function(){a.f();});" = true := by kernel_rfl
example : accepted " var A=class{#go(){return 11;}static f(){return this.#go();}};assert.sameValue(A.f.call(new A()),11);assert.throws(TypeError,function(){A.f();});" = true := by kernel_rfl
example : accepted " class C{static #o(a,b,c){}static id(){return this.#o;}}assert.sameValue(C.id().length,3);" = true := by kernel_rfl
example : accepted " class C{#\\u2118(){}id(){return this.#℘;}}assert.sameValue(new C().id().name,'#℘');" = true := by kernel_rfl
example : accepted " class C{#k=1;write(v){return this.#k=v;}read(){return this.#k;}}let c=new C();assert.sameValue(c.write(2),c.read());" = true := by kernel_rfl

-- A mismatch or abrupt completion prevents success.
example : accepted "class A{#m(a,b){return 9;}key(){return this.#m;}}let a=new A();let b=new A();assert.notSameValue(a.key(),b.key());" = false := by kernel_rfl
example : accepted "class A{#m(a,b){return 9;}key(){return this.#m;}}let a=new A();let b=new A();assert.sameValue(a.key().name,'m');" = false := by kernel_rfl
example : accepted "class A{#m(a,b){return 9;}key(){return this.#m;}}let a=new A();let b=new A();assert.sameValue(a.key().length,0);" = false := by kernel_rfl
example : accepted "function build(){return class{#m(){return 2;}key(){return this.#m;}go(){return this.#m();}}}var C1=build();var C2=build();var a=new C1();var b=new C2();assert.sameValue(C1,C2);" = false := by kernel_rfl
example : accepted "function build(){return class{#m(){return 2;}key(){return this.#m;}go(){return this.#m();}}}var C1=build();var C2=build();var a=new C1();var b=new C2();assert.sameValue(a.key(),b.key());" = false := by kernel_rfl
example : accepted "function build(){return class{#m(){return 2;}key(){return this.#m;}go(){return this.#m();}}}var C1=build();var C2=build();var a=new C1();var b=new C2();assert.throws(TypeError,function(){a.go();});" = false := by kernel_rfl
example : accepted "let make=function(){class A{#f=5;see(o){return o.#f;}}return new A();};let a=make();let b=make();assert.throws(TypeError,function(){b.see(b);});" = false := by kernel_rfl
example : accepted "class Outer{#n=4;child(){var box=this;return class extends Outer{#n=7;value(){return this.#n;}}} read(){return this.#n;}} let a=new Outer();let Inner=a.child();let b=new Inner();assert.sameValue(b.value(),4);" = false := by kernel_rfl
example : accepted "class Outer{#n=4;child(){var box=this;return class extends Outer{change(){this.#n=2;}}} read(){return this.#n;}} let a=new Outer();let Inner=a.child();let b=new Inner();b.change();assert.sameValue(a.read(),2);" = false := by kernel_rfl
example : accepted "class Outer{#n=4;child(){var box=this;return class extends Outer{change(){box.#n=2;}}} read(){return this.#n;}} let a=new Outer();let Inner=a.child();let b=new Inner();b.change();assert.sameValue(b.read(),2);" = false := by kernel_rfl
example : accepted "class Outer{#n=4;child(){var box=this;return class extends Outer{value(){return box.#n;}}} read(){return this.#n;}} let a=new Outer();let Inner=a.child();let b=new Inner();assert.throws(TypeError,function(){b.value();});" = false := by kernel_rfl
example : accepted "class S{set #s(v){this.saved=v;}setBase(v){this.#s=v;}}class C extends S{set #s(v){this.other=v;}setChild(v){return this.#s=v;}}let c=new C();let s=new S();c.setBase(1);c.setChild(2);assert.sameValue(c.saved,2);" = false := by kernel_rfl
example : accepted "class S{set #s(v){this.saved=v;}setBase(v){this.#s=v;}}class C extends S{set #s(v){this.other=v;}setChild(v){return this.#s=v;}}let c=new C();let s=new S();assert.throws(TypeError,function(){c.setBase.call(s,7);});" = false := by kernel_rfl
example : accepted "class X{#k(){return this.tag;}id(){return this.#k;}}let x=new X();let z={tag:4};assert.sameValue(x.id().call(z),undefined);" = false := by kernel_rfl
example : accepted "class S{go(){return 3;}}class A extends S{#call(){return super.go();}f(o){return this.#call.call(o);}}let a=new A();let p={};assert.sameValue(a.f(p),undefined);" = false := by kernel_rfl
example : accepted "class A{static #go(){return 7;}f(){return this.#go();}}let a=new A();assert.throws(TypeError,function(){a.f.call(A);});" = false := by kernel_rfl
example : accepted " class A{Inner=class{#a(){}key(){return this.#a;}}}let a=new A();let b=new A();let c=new a.Inner();let d=new b.Inner();assert.sameValue(c.key(),d.key());" = false := by kernel_rfl
example : accepted " class C{#k=1;write(v){return this.#k=v;}read(){return this.#k;}}let c=new C();assert.notSameValue(c.write(2),c.read());" = false := by kernel_rfl

-- Invalid class elements, ASI boundaries and bindings.
example : accepted " class A{#x;#x;}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{#x;static #x;}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{#constructor;}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{set #x(){}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{get #x(v){}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{f(a,a){}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{f(arguments){}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{f(){return this.#z;}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{#x;}class B extends A{f(){return this.#x;}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{Inner=class{#x;};f(){return this.#x;}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{Inner=class{z(){return this.#x;}}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{static #o(){}#\\u{6F};}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{#k(){throw\nnew Test262Error();}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{#k(){}#k(){}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class A{}let A=1;assert.sameValue(A,1);" = false := by kernel_rfl

-- Unsupported syntax or values are never used to certify a Script.
example : accepted " class C{#x=1;f(){return\nthis.#x;}}assert.sameValue(new C().f(),1);" = false := by kernel_rfl
example : accepted " class C{#x;f(){return this.#x;}}let c=new C();assert.throws(TypeError,function(){missing.f();});" = false := by kernel_rfl
example : accepted " class C{#x;f(){return this.#x;}}let c=new C();assert.throws(TypeError,function(){c.missing();});" = false := by kernel_rfl
example : accepted " class C{#x;f(){return this.#x;}}let c=new C();assert.throws(TypeError,function(){c.f.call(undefined);});" = false := by kernel_rfl
example : accepted " class A{get #x(){}set #x(v){}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class C{f(){return this.__proto__;}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class C{#x=1;child(){var box=this;return class box{f(){return box.#x;}}}}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class C{#x=1;child(){var box=this;return class D extends C{f(){return box.#x;}}}}let bad=new C();" = false := by kernel_rfl
example : accepted " function make(){return\nclass {#x;};}let A=make();assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " class C{#x=1;f(){return this.#x;}}let c=new C();assert.sameValue(c.f(),1);garbage();" = false := by kernel_rfl
example : accepted " class C{#x=1;}let c=new C();" = false := by kernel_rfl
example : accepted " var assert=1;class C{}assert.sameValue(1,1);" = false := by kernel_rfl
example : accepted " var undefined=1;class C{}assert.sameValue(undefined,1);" = false := by kernel_rfl
example : accepted " class C{f(){return 2;}}assert.sameValue(unknown,unknown);" = false := by kernel_rfl
example : accepted " class C{#x=3;f(){return this.#x;}}let c=new C();assert.throws(TypeError,function(){c.f();throw new TypeError();});" = false := by kernel_rfl
example : accepted " class C{#x;f(){return this.#x;}}let c=new C();assert.throws(TypeError,function(){c.f.call(notDefined);});" = false := by kernel_rfl
example : accepted " class A{get #x(){throw new Test262Error();}f(){return this.#x;}}let a=new A();assert.throws(TypeError,function(){a.f();});" = false := by kernel_rfl

end Tests
end JsProof.Test262.Classes.Fresh
