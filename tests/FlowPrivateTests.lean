import FlowSpecs
import Test262Reflexivity

/-! Private environments, receiver checks and accessor calls. -/
set_option maxHeartbeats 63000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PrivateTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 2100 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem field :
    observe "function go(){class C{#x=4;read(){return this.#x}}return new C().read()===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem write :
    observe "function go(){class C{#x;read(v){return (this.#x=v)===this.#x}}return new C().read(4)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method :
    observe "function go(){class C{#x=5;#read(){return this.#x}read(){return this.#read()}}return new C().read()===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem presence :
    observe "function go(){class C{#x;static has(x){return #x in x}}return C.has(new C())&&!C.has(C)&&!C.has(C.prototype)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pair :
    observe "function go(){class C{#v;get #x(){return this.#v}set #x(v){this.#v=v+1}f(){return (this.#x=2)===2&&this.#x===3}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem block :
    observe "function go(){class C{static #x=1;static{let a=this.#x;this.y=++this.#x+a}static z=this.y}return C.z===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem lexical :
    observe "function go(){const make=()=>class{#x;static has(o){return #x in o}};const A=make();const B=make();const a=new A();return A.has(a)&&!B.has(a)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nullAssignment :
    observe "function go(){let k=0;class C{#x;static write(o){o.#x=++k}}try{C.write(null)}catch{}return k===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem stamped :
    observe "function go(){class A{constructor(o){return o}}class B extends A{#x=3;static r(o){return o.#x}}const o={};new B(o);return B.r(o)===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem staticFields :
    observe "function go(){class A{static #x=3;static f(){return this.#x}}class B extends A{}return B.f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem unset :
    observe "function go(){class C{#x;read(){return this.#x===undefined&&#x in this}}return new C().read()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem self_absent :
    observe "function go(){class C{#x=#x in this;read(){return this.#x}}return new C().read()===false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem later_absent :
    observe "function go(){class C{a=#x in this;#x;b=#x in this}const c=new C();return !c.a&&c.b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem early_read :
    observe "function go(){class C{x=this.#x;#x}new C()}" =
      .done (.error .typeError) := by kernel_rfl

theorem early_method :
    observe "function go(){class C{x=this.#foo();#foo(){return 3}}return new C().x===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_pair :
    observe "function go(){class C{a=this.#x;get #x(){return 5}set #x(v){this.b=v}c=this.#x=1}const c=new C();return c.a===5&&c.b===1&&c.c===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reverse_pair :
    observe "function go(){class C{set #x(v){this.y=v}f(){this.#x=2;return this.#x}get #x(){return this.y}}return new C().f()===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem named_method :
    observe "function go(){class C{#m(a,b){}f(){return this.#m.name==='#m'&&this.#m.length===2}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem named_field :
    observe "function go(){class C{#x=()=>1;#y=function(){};#z=class{};f(){return this.#x.name==='#x'&&this.#y.name==='#y'&&this.#z.name==='#z'}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem named_assignment :
    observe "function go(){class C{#x;f(){this.#x=function(){};return this.#x.name===''}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shared_method :
    observe "function go(){class C{#m(){}f(){return this.#m}}return new C().f()===new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem unique_field :
    observe "function go(){class C{#m=()=>1;f(){return this.#m}}return new C().f()!==new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_as_value :
    observe "function go(){class C{#m(){return this}f(){return this.#m}}const f=new C().f();return f()===undefined&&f.call(null)===null}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_callable :
    observe "function go(){class C{get #m(){return function(){return this}}f(){return this.#m()===this}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_super :
    observe "function go(){class A{f(){return this.x}}class C extends A{x=3;#g(){return super.f()}run(){return this.#g()}}return new C().run()===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_super :
    observe "function go(){class A{static f(){return this}}class C extends A{static #g(){return super.f()}static value=this.#g()}return C.value===C}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mutable :
    observe "function go(){class C{#v=2;f(){const a=this.#v++;const b=++this.#v;this.#v*=3;return a===2&&b===4&&this.#v===12}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem logical :
    observe "function go(){class C{#v;f(){let k=0;this.#v??=4;this.#v||=++k;this.#v&&=3;return this.#v===3&&k===0}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_skip :
    observe "function go(){class C{get #v(){return 3}f(){return (this.#v||=9)===3}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem big :
    observe "function go(){class C{#v=4n;f(){return this.#v++===4n&&this.#v===5n}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_method_readonly :
    observe "function go(){class C{#m(){}f(){this.#m=2}}new C().f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem missing_getter :
    observe "function go(){class C{set #x(v){}f(){return this.#x}}new C().f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem missing_setter :
    observe "function go(){class C{get #x(){return 1}f(){this.#x=2}}new C().f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem throwing_setter :
    observe "function go(){let n=0;class C{set #x(v){n=v;throw 5}f(){this.#x=2}}try{new C().f()}catch(e){return n===2&&e===5}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem throwing_getter :
    observe "function go(){let n=0;class C{get #x(){n=1;throw 5}f(){this.#x(++n)}}try{new C().f()}catch(e){return n===1&&e===5}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem noncallable :
    observe "function go(){let n=0;class C{#x=1;f(){this.#x(++n)}}try{new C().f()}catch{}return n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem brand_first :
    observe "function go(){let n=0;class C{#m(){}static f(o){o.#m(++n)}}try{C.f({})}catch{}return n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem setter_absent_probe :
    observe "function go(){class C{set #x(v){throw 2}f(){return #x in this}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_probe :
    observe "function go(){class C{get #x(){throw 2}f(){return #x in this}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem probe_precedence :
    observe "function go(){class C{#x;f(){return #x in this===true&&true===#x in this}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem probe_throw :
    observe "function go(){class C{#x;f(){return #x in (()=>{throw 2})()}}try{new C().f()}catch(e){return e===2}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem primitive_probe :
    observe "function go(){class C{#x;static test(o){return #x in o}}C.test(3)}" =
      .done (.error .typeError) := by kernel_rfl

theorem null_probe :
    observe "function go(){class C{#x;static test(o){return #x in o}}C.test(null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem undefined_read :
    observe "function go(){class C{#x;static read(o){return o.#x}}C.read()}" =
      .done (.error .typeError) := by kernel_rfl

theorem number_read :
    observe "function go(){class C{#x;static read(o){return o.#x}}C.read(1)}" =
      .done (.error .typeError) := by kernel_rfl

theorem simple_base :
    observe "function go(){let n=0;class C{#x;static read(o){o.#x=++n}}try{C.read({})}catch{}return n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem compound_base :
    observe "function go(){let n=0;class C{#x;static read(o){o.#x+=++n}}try{C.read({})}catch{}return n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem rhs_before_brand :
    observe "function go(){class C{#x;static f(o){o.#x=(()=>{throw 7})()}}try{C.f({})}catch(e){return e===7}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem base_once :
    observe "function go(){let n=0;class C{#x=1;receiver(){n++;return this}f(){this.receiver().#x+=3;return n===1&&this.#x===4}}return new C().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem side_effect_assignment :
    observe "function go(){class A{constructor(o){return o}}class C extends A{#x;static f(o){o.#x=new C(o);return o.#x===o}}return C.f({})}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.PrivateTests

#print axioms JsProof.Flow.PrivateTests.field
#print axioms JsProof.Flow.PrivateTests.write
#print axioms JsProof.Flow.PrivateTests.method
#print axioms JsProof.Flow.PrivateTests.presence
#print axioms JsProof.Flow.PrivateTests.pair
#print axioms JsProof.Flow.PrivateTests.block
#print axioms JsProof.Flow.PrivateTests.lexical
#print axioms JsProof.Flow.PrivateTests.nullAssignment
#print axioms JsProof.Flow.PrivateTests.stamped
#print axioms JsProof.Flow.PrivateTests.staticFields
#print axioms JsProof.Flow.PrivateTests.unset
#print axioms JsProof.Flow.PrivateTests.self_absent
#print axioms JsProof.Flow.PrivateTests.later_absent
#print axioms JsProof.Flow.PrivateTests.early_read
#print axioms JsProof.Flow.PrivateTests.early_method
#print axioms JsProof.Flow.PrivateTests.method_pair
#print axioms JsProof.Flow.PrivateTests.reverse_pair
#print axioms JsProof.Flow.PrivateTests.named_method
#print axioms JsProof.Flow.PrivateTests.named_field
#print axioms JsProof.Flow.PrivateTests.named_assignment
#print axioms JsProof.Flow.PrivateTests.shared_method
#print axioms JsProof.Flow.PrivateTests.unique_field
#print axioms JsProof.Flow.PrivateTests.method_as_value
#print axioms JsProof.Flow.PrivateTests.getter_callable
#print axioms JsProof.Flow.PrivateTests.method_super
#print axioms JsProof.Flow.PrivateTests.static_super
#print axioms JsProof.Flow.PrivateTests.mutable
#print axioms JsProof.Flow.PrivateTests.logical
#print axioms JsProof.Flow.PrivateTests.getter_skip
#print axioms JsProof.Flow.PrivateTests.big
#print axioms JsProof.Flow.PrivateTests.instance_method_readonly
#print axioms JsProof.Flow.PrivateTests.missing_getter
#print axioms JsProof.Flow.PrivateTests.missing_setter
#print axioms JsProof.Flow.PrivateTests.throwing_setter
#print axioms JsProof.Flow.PrivateTests.throwing_getter
#print axioms JsProof.Flow.PrivateTests.noncallable
#print axioms JsProof.Flow.PrivateTests.brand_first
#print axioms JsProof.Flow.PrivateTests.setter_absent_probe
#print axioms JsProof.Flow.PrivateTests.getter_probe
#print axioms JsProof.Flow.PrivateTests.probe_precedence
#print axioms JsProof.Flow.PrivateTests.probe_throw
#print axioms JsProof.Flow.PrivateTests.primitive_probe
#print axioms JsProof.Flow.PrivateTests.null_probe
#print axioms JsProof.Flow.PrivateTests.undefined_read
#print axioms JsProof.Flow.PrivateTests.number_read
#print axioms JsProof.Flow.PrivateTests.simple_base
#print axioms JsProof.Flow.PrivateTests.compound_base
#print axioms JsProof.Flow.PrivateTests.rhs_before_brand
#print axioms JsProof.Flow.PrivateTests.base_once
#print axioms JsProof.Flow.PrivateTests.side_effect_assignment
