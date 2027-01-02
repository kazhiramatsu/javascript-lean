import FlowStaging

/-! Binding initialization, static keys and constructor targets. -/
set_option maxHeartbeats 60000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.HeritageTests

private abbrev observe := TestStage.observe 1800

theorem bound_default :
    observe "function go(){class A{constructor(x,y){this.z=x+y;this.t=new.target}}class B extends A{}const F=B.bind(null,3n);const x=new F(5n);return x.z===8n&&x.t===B&&Object.getPrototypeOf(x)===B.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem explicit_target :
    observe "function go(){class A{constructor(){this.t=new.target}}class B extends A{constructor(){const f=()=>super();const res=f();this.z=new.target;this.saved=res}}const b=new B();return b.z===B&&b.t===B&&b.saved===b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem hidden_target :
    observe "function go(){class A{x=new.target;static y=new.target}return new A().x===undefined&&A.y===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem field_shadow :
    observe "function go(){const x=4;class A{y=x;constructor(x){this.z=x}}const a=new A(7);return a.y===4&&a.z===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem field_no_setter :
    observe "function go(){let n=0;class A{set x(v){n++}}class B extends A{x=4}const b=new B();return b.x===4&&n===0&&Object.hasOwn(b,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_no_setter :
    observe "function go(){let n=0;class A{static set x(v){n++}}class B extends A{static x=4}return B.x===4&&n===0&&Object.hasOwn(B,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem readied :
    observe "function go(){class A{constructor(){this.res=this.f()}} class B extends A{y=7;f(){return this.y}}const b=new B();return b.res===undefined&&b.y===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_pair :
    observe "function go(){class A{set x(v){this.y=v}get x(){return this.y}}const a=new A();a.x=9;return a.x===9&&!Object.hasOwn(a,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem committed :
    observe "function go(){let n=0;const o={};class A{constructor(){return o}}class B extends A{x=++n;y=(()=>{throw 5}) ();z=++n}try{new B()}catch(e){return e===5&&n===1&&o.x===1&&!Object.hasOwn(o,'y')&&!Object.hasOwn(o,'z')}return false}" =
      .done (.ok (flag true)) := by kernel_staged

theorem failed_binding :
    observe "function go(){let getter;class A{}class B extends A{y=7;z=(()=>{throw 3})();constructor(){getter=()=>this;super()}}try{new B()}catch(e){return e===3&&getter().y===7}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem escaped_before :
    observe "function go(){let getter;class A extends null{constructor(){getter=()=>this;return {}}}new A();getter()}" =
      .done (.error .referenceError) := by kernel_rfl

theorem one_static :
    observe "function go(){let n=0;class A{static x=++n;y=++n}const x=new A();const y=new A();return A.x===1&&x.y===2&&y.y===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_ready :
    observe "function go(){class A{static x=this.f();static f(){return 8}}return A.x===8}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_new :
    observe "function go(){class A{static sample=new A();x=7}return A.sample.x===7&&A.sample.constructor===A}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem decl_early :
    observe "function go(){new A();class A{}}" =
      .done (.error .referenceError) := by kernel_rfl

theorem key_early :
    observe "function go(){class A{[A](){} }}" =
      .done (.error .referenceError) := by kernel_rfl

theorem shadow_name :
    observe "function go(){const A=4;const B=class A{static get nameRef(){return A}};return B.nameRef===B&&A===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inner_name :
    observe "function go(){class A{static reset(){A=7}}A.reset()}" =
      .done (.error .typeError) := by kernel_rfl

theorem anonymous :
    observe "function go(){const A=class {};const B=class C extends A{};return A.name==='A'&&B.name==='C'&&A.length===0&&B.length===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem arity :
    observe "function go(){class A{constructor(x,y){this.x=x}}class B extends A{}return A.length===2&&B.length===0&&new B(7,8).x===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem field_names :
    observe "function go(){class A{f=()=>0;['g']=function(){};static h=class{}}const a=new A();return a.f.name==='f'&&a.g.name==='g'&&A.h.name==='h'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_bind :
    observe "function go(){class A{static bind(){return this}}class B extends A{}return B.bind()===B}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_extracted :
    observe "function go(){class A{static x=2;static f(){return this.x}}class B extends A{static g(){return super.f()}}const g=B.g;return g.call({x:3})===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_metadata :
    observe "function go(){class A{constructor(x){}}class B extends A{static f(){return super.name+super.length}}return B.f()==='A1'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem write_static :
    observe "function go(){class A{static x=3}class B extends A{static f(){super.x+=4}}B.f();return B.x===7&&A.x===3}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.HeritageTests

#print axioms JsProof.Flow.HeritageTests.bound_default
#print axioms JsProof.Flow.HeritageTests.explicit_target
#print axioms JsProof.Flow.HeritageTests.hidden_target
#print axioms JsProof.Flow.HeritageTests.field_shadow
#print axioms JsProof.Flow.HeritageTests.field_no_setter
#print axioms JsProof.Flow.HeritageTests.static_no_setter
#print axioms JsProof.Flow.HeritageTests.readied
#print axioms JsProof.Flow.HeritageTests.getter_pair
#print axioms JsProof.Flow.HeritageTests.committed
#print axioms JsProof.Flow.HeritageTests.failed_binding
#print axioms JsProof.Flow.HeritageTests.escaped_before
#print axioms JsProof.Flow.HeritageTests.one_static
#print axioms JsProof.Flow.HeritageTests.method_ready
#print axioms JsProof.Flow.HeritageTests.static_new
#print axioms JsProof.Flow.HeritageTests.decl_early
#print axioms JsProof.Flow.HeritageTests.key_early
#print axioms JsProof.Flow.HeritageTests.shadow_name
#print axioms JsProof.Flow.HeritageTests.inner_name
#print axioms JsProof.Flow.HeritageTests.anonymous
#print axioms JsProof.Flow.HeritageTests.arity
#print axioms JsProof.Flow.HeritageTests.field_names
#print axioms JsProof.Flow.HeritageTests.static_bind
#print axioms JsProof.Flow.HeritageTests.static_extracted
#print axioms JsProof.Flow.HeritageTests.static_metadata
#print axioms JsProof.Flow.HeritageTests.write_static
