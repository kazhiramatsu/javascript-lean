import FlowStaging

/-! Class heritage, field order and initial constructor behavior. -/
set_option maxHeartbeats 60000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.HeritageTests

private abbrev observe := TestStage.observe 1800

theorem empty :
    observe "function go(){class A{}const a=new A();return a.constructor===A}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem derived :
    observe "function go(){class A{x=2;constructor(y){this.y=y}} class B extends A{z=this.y+this.x}const b=new B(3);return b.z===5&&b.constructor===B}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem alternate :
    observe "function go(){class A{constructor(){return {x:4}}} class B extends A{z=this.x+1;constructor(){super()}}const b=new B();return b.z===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem before :
    observe "function go(){class A{} class B extends A{constructor(){const f=()=>this;super();this.f=f}}const b=new B();return b.f()===b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_method :
    observe "function go(){class A{static f(){return this.x}}class B extends A{static x=4;static g(){return super.f()}}return B.g()===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem change :
    observe "function go(){class A{}class B extends A{constructor(){super()}}class C{x=4}Object.setPrototypeOf(B,C);return new B().x===4&&Object.getPrototypeOf(B)===C}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem late :
    observe "function go(){class A extends A{}}" =
      .done (.error .referenceError) := by kernel_rfl

theorem duplicate :
    observe "function go(){let n=0;class A{constructor(){n++}}class B extends A{constructor(){super();try{super()}catch{}}}new B();return n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem uninitialized :
    observe "function go(){class A extends null{constructor(){return this}}new A()}" =
      .done (.error .referenceError) := by kernel_rfl

theorem computed :
    observe "function go(){let x='a';class A{[x]=5;['f'](){return this.a}}return new A().f()===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_pair :
    observe "function go(){class A{}class B extends A{}return Object.getPrototypeOf(B)===A&&Object.getPrototypeOf(B.prototype)===A.prototype&&Object.getPrototypeOf(new B())===B.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem ctor_flags :
    observe "function go(){class A{}const p=Object.getOwnPropertyDescriptor(A,'prototype');const c=Object.getOwnPropertyDescriptor(A.prototype,'constructor');return !p.configurable&&!p.writable&&!p.enumerable&&p.value===A.prototype&&c.configurable&&c.writable&&!c.enumerable&&c.value===A}" =
      .done (.ok (flag true)) := by kernel_staged

theorem field_flags :
    observe "function go(){class A{x}const a=new A();const p=Object.getOwnPropertyDescriptor(a,'x');return p.configurable&&p.writable&&p.enumerable&&p.value===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_flags :
    observe "function go(){class A{x(){return 1}}const p=Object.getOwnPropertyDescriptor(A.prototype,'x');return p.configurable&&p.writable&&!p.enumerable&&p.value.name==='x'&&p.value()===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem field_order :
    observe "function go(){let s='';class A{x=(s+='a');constructor(){s+='b'}}class B extends A{y=(s+='c');constructor(){s+='x';super();s+='y'}}new B();return s==='xabcy'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_order :
    observe "function go(){let s='';class A{static [s+='a']=(s+='c');[s+='b']=(s+='d')}const a=new A();return s==='abcd'&&A.a==='abc'&&a.ab==='abcd'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_read :
    observe "function go(){class A{static get x(){return this.y+1}}class B extends A{static y=3;static value=super.x}return B.value===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_set :
    observe "function go(){class A{static set x(v){this.y=v}}class B extends A{static f(){super.x=8}}B.f();return B.y===8&&!Object.hasOwn(A,'y')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_proto :
    observe "function go(){class A{static f(){return super.name}}return A.f()===''&&typeof Object.getPrototypeOf(A)==='function'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_override :
    observe "function go(){class A{static call(x){return x}}class B extends A{}return B.call(7)===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherited_name :
    observe "function go(){class A{}class B extends A{}delete B.name;return B.name==='A'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem object_field :
    observe "function go(){const obj={['X']:class{}};return obj.X.name==='X'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem return_value :
    observe "function go(){class A extends null{constructor(){return 1}}new A()}" =
      .done (.error .typeError) := by kernel_rfl

theorem uninit_key :
    observe "function go(){let n=0;class A extends null{constructor(){try{super[n++]}catch{}return {}}}new A();return n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reassign :
    observe "function go(){class A{f(){return A}}const B=A;A=7;return new B().f()===B}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem capture :
    observe "function go(){let read;class A{}class B extends A{x=read();constructor(){read=()=>this;super()}}const o=new B();return o.x===o&&read()===o}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem derived_target :
    observe "function go(){class A{constructor(){this.t=new.target}}class B extends A{}class C extends B{}const c=new C();return c.t===C&&Object.getPrototypeOf(c)===C.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem constructor_proto :
    observe "function go(){class A{constructor(x){this.x=x;this.nt=new.target}}class B extends A{}class C{}const z=Reflect.construct(B,[4n],C);return z.x===4n&&z.nt===C&&Object.getPrototypeOf(z)===C.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.HeritageTests

#print axioms JsProof.Flow.HeritageTests.empty
#print axioms JsProof.Flow.HeritageTests.derived
#print axioms JsProof.Flow.HeritageTests.alternate
#print axioms JsProof.Flow.HeritageTests.before
#print axioms JsProof.Flow.HeritageTests.static_method
#print axioms JsProof.Flow.HeritageTests.change
#print axioms JsProof.Flow.HeritageTests.late
#print axioms JsProof.Flow.HeritageTests.duplicate
#print axioms JsProof.Flow.HeritageTests.uninitialized
#print axioms JsProof.Flow.HeritageTests.computed
#print axioms JsProof.Flow.HeritageTests.proto_pair
#print axioms JsProof.Flow.HeritageTests.ctor_flags
#print axioms JsProof.Flow.HeritageTests.field_flags
#print axioms JsProof.Flow.HeritageTests.method_flags
#print axioms JsProof.Flow.HeritageTests.field_order
#print axioms JsProof.Flow.HeritageTests.key_order
#print axioms JsProof.Flow.HeritageTests.static_read
#print axioms JsProof.Flow.HeritageTests.static_set
#print axioms JsProof.Flow.HeritageTests.static_proto
#print axioms JsProof.Flow.HeritageTests.static_override
#print axioms JsProof.Flow.HeritageTests.inherited_name
#print axioms JsProof.Flow.HeritageTests.object_field
#print axioms JsProof.Flow.HeritageTests.return_value
#print axioms JsProof.Flow.HeritageTests.uninit_key
#print axioms JsProof.Flow.HeritageTests.reassign
#print axioms JsProof.Flow.HeritageTests.capture
#print axioms JsProof.Flow.HeritageTests.derived_target
#print axioms JsProof.Flow.HeritageTests.constructor_proto
