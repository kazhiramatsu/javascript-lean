import FlowSpecs
import Test262Reflexivity

/-! Class heritage, binding order, replacement objects and strict early errors. -/
set_option maxHeartbeats 60000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.HeritageTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 1800 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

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
      .done (.ok (flag true)) := by kernel_rfl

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
      .done (.ok (flag true)) := by kernel_rfl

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

theorem home_changed :
    observe "function go(){class A{f(){return 1}}class B extends A{f(){return super.f()}}const b=new B();const r=b.f();Object.setPrototypeOf(B.prototype,{f(){return 4}});return r===1&&b.f()===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem parent_first :
    observe "function go(){class A{constructor(){this.x=1}}class C{constructor(){this.x=2}}class B extends A{constructor(){super(Object.setPrototypeOf(B,C))}}const b=new B();return b.x===1&&new B().x===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem invalid_args :
    observe "function go(){let n=0;class A extends null{constructor(){super(++n)}}try{new A()}catch{}return n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem parent_null :
    observe "function go(){class A extends null{}new A()}" =
      .done (.error .typeError) := by kernel_rfl

theorem direct_call :
    observe "function go(){class A{} A()}" =
      .done (.error .typeError) := by kernel_rfl

theorem before_read :
    observe "function go(){class A{}class B extends A{constructor(){this.x=1;super()}}new B()}" =
      .done (.error .referenceError) := by kernel_rfl

theorem absent_parent :
    observe "function go(){class A{}class B extends A{constructor(){}}new B()}" =
      .done (.error .referenceError) := by kernel_rfl

theorem throws_args :
    observe "function go(){let n=0;class A{constructor(){n++}}class B extends A{constructor(){super((()=>{throw 5})())}}try{new B()}catch(e){return e===5&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem closed_alloc :
    observe "function go(){const a=Object.preventExtensions({});class A{constructor(){return a}}class B extends A{x=4}new B()}" =
      .done (.error .typeError) := by kernel_rfl

theorem extends_arrow :
    observe "function go(){class A extends (()=>0){}}" =
      .done (.error .typeError) := by kernel_rfl

theorem invalid_proto :
    observe "function go(){const A=function(){};A.prototype=4;class B extends A{}}" =
      .done (.error .typeError) := by kernel_rfl

theorem extends_bound :
    observe "function go(){class A{}class B extends A.bind(null){}}" =
      .done (.error .typeError) := by kernel_rfl

theorem top_parent :
    observe "function go(){class B extends Parent{y=this.x*2}const b=new B(4);return b.x===4&&b.y===8&&b.t===B}function Parent(x){this.x=x;this.t=new.target}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_setter :
    observe "function go(){class A{['__proto__']=4}const a=new A();return a.__proto__===4&&Object.getPrototypeOf(a)===A.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem effectful_key :
    observe "function go(){let n=0;class A{[++n]=n}const a=new A();const b=new A();return n===1&&a[1]===1&&b[1]===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem replace_proto :
    observe "function go(){class A{}A.prototype={}}" =
      .done (.error .typeError) := by kernel_rfl

theorem class_callable :
    observe "function go(){class A{}return typeof A==='function'&&typeof A.prototype==='object'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem parent_null_ok :
    observe "function go(){class A extends null{constructor(){return {x:7}}}return Object.getPrototypeOf(A.prototype)===null&&new A().x===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem derived_undefined :
    observe "function go(){class A{}class B extends A{constructor(){super();return undefined}}return new B().constructor===B}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem unseen :
    observe "function go(){class A{}class B extends A{constructor(){super();return 0}}new B()}" =
      .done (.error .typeError) := by kernel_rfl

theorem method_not_constructor :
    observe "function go(){class A{m(){}}new A.prototype.m()}" =
      .done (.error .typeError) := by kernel_rfl

theorem computed_constructor :
    observe "function go(){class A{['constructor'](){return 7}}const a=new A();return a.constructor()===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_prototype :
    observe "function go(){class A{static ['prototype'](){}}}" =
      .done (.error .typeError) := by kernel_rfl

theorem static_proto_field :
    observe "function go(){class A{static ['prototype']=1}}" =
      .done (.error .typeError) := by kernel_rfl

theorem static_cycle :
    observe "function go(){class A{}class B extends A{}Object.setPrototypeOf(A,B)}" =
      .done (.error .typeError) := by kernel_rfl

theorem null_updated :
    observe "function go(){class A{}class B extends A{}Object.setPrototypeOf(B,null);new B()}" =
      .done (.error .typeError) := by kernel_rfl

theorem invalidated :
    observe "function go(){class A{}class B extends A{}Object.setPrototypeOf(B,{});new B()}" =
      .done (.error .typeError) := by kernel_rfl

theorem method_callbase :
    observe "function go(){class A{static get x(){return this.v}}class B extends A{static v=5}return B.x===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem syntax_dup :
    observe "function go(){class A{constructor(){}constructor(){}}}" =
      .parsedError := by kernel_rfl

theorem syntax_static :
    observe "function go(){class A{static prototype(){}}}" =
      .parsedError := by kernel_rfl

theorem syntax_constructor_name :
    observe "function go(){class A{constructor=4}}" =
      .parsedError := by kernel_rfl

theorem syntax_ctor_get :
    observe "function go(){class A{get constructor(){return 4}}}" =
      .parsedError := by kernel_rfl

theorem syntax_parent :
    observe "function go(){class A{constructor(){super()}}}" =
      .parsedError := by kernel_rfl

theorem syntax_method_call :
    observe "function go(){class A extends null{f(){super()}}}" =
      .parsedError := by kernel_rfl

theorem syntax_static_call :
    observe "function go(){class A extends null{static f(){super()}}}" =
      .parsedError := by kernel_rfl

theorem syntax_field_call :
    observe "function go(){class A extends null{x=super()}}" =
      .parsedError := by kernel_rfl

theorem syntax_masked :
    observe "function go(){class A extends null{constructor(){const f=function(){super()}}}}" =
      .parsedError := by kernel_rfl

theorem syntax_multiple :
    observe "function go(){class A{}let A;}" =
      .parsedError := by kernel_rfl

theorem syntax_name :
    observe "function go(){const A=class eval{}}" =
      .parsedError := by kernel_rfl

theorem syntax_no_name :
    observe "function go(){class {}}" =
      .parsedError := by kernel_rfl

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
#print axioms JsProof.Flow.HeritageTests.home_changed
#print axioms JsProof.Flow.HeritageTests.parent_first
#print axioms JsProof.Flow.HeritageTests.invalid_args
#print axioms JsProof.Flow.HeritageTests.parent_null
#print axioms JsProof.Flow.HeritageTests.direct_call
#print axioms JsProof.Flow.HeritageTests.before_read
#print axioms JsProof.Flow.HeritageTests.absent_parent
#print axioms JsProof.Flow.HeritageTests.throws_args
#print axioms JsProof.Flow.HeritageTests.closed_alloc
#print axioms JsProof.Flow.HeritageTests.extends_arrow
#print axioms JsProof.Flow.HeritageTests.invalid_proto
#print axioms JsProof.Flow.HeritageTests.extends_bound
#print axioms JsProof.Flow.HeritageTests.top_parent
#print axioms JsProof.Flow.HeritageTests.proto_setter
#print axioms JsProof.Flow.HeritageTests.effectful_key
#print axioms JsProof.Flow.HeritageTests.replace_proto
#print axioms JsProof.Flow.HeritageTests.class_callable
#print axioms JsProof.Flow.HeritageTests.parent_null_ok
#print axioms JsProof.Flow.HeritageTests.derived_undefined
#print axioms JsProof.Flow.HeritageTests.unseen
#print axioms JsProof.Flow.HeritageTests.method_not_constructor
#print axioms JsProof.Flow.HeritageTests.computed_constructor
#print axioms JsProof.Flow.HeritageTests.static_prototype
#print axioms JsProof.Flow.HeritageTests.static_proto_field
#print axioms JsProof.Flow.HeritageTests.static_cycle
#print axioms JsProof.Flow.HeritageTests.null_updated
#print axioms JsProof.Flow.HeritageTests.invalidated
#print axioms JsProof.Flow.HeritageTests.method_callbase
#print axioms JsProof.Flow.HeritageTests.syntax_dup
#print axioms JsProof.Flow.HeritageTests.syntax_static
#print axioms JsProof.Flow.HeritageTests.syntax_constructor_name
#print axioms JsProof.Flow.HeritageTests.syntax_ctor_get
#print axioms JsProof.Flow.HeritageTests.syntax_parent
#print axioms JsProof.Flow.HeritageTests.syntax_method_call
#print axioms JsProof.Flow.HeritageTests.syntax_static_call
#print axioms JsProof.Flow.HeritageTests.syntax_field_call
#print axioms JsProof.Flow.HeritageTests.syntax_masked
#print axioms JsProof.Flow.HeritageTests.syntax_multiple
#print axioms JsProof.Flow.HeritageTests.syntax_name
#print axioms JsProof.Flow.HeritageTests.syntax_no_name
