import FlowSpecs
import Test262Reflexivity

/-! Private initializers, stamping, static blocks and early errors. -/
set_option maxHeartbeats 63000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PrivateInstallTests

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

theorem shadow :
    observe "function go(){class A{#x=1;a(){return this.#x}}class B extends A{#x=2;b(){return this.#x}}const b=new B();return b.a()===1&&b.b()===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem sibling :
    observe "function go(){class A{#x;f(o){return o.#x}}class B{#x}new A().f(new B())}" =
      .done (.error .typeError) := by kernel_rfl

theorem static_sibling :
    observe "function go(){class A{static #x;static f(o){return #x in o}}class B{static #x}return A.f(A)&&!A.f(B)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_pair :
    observe "function go(){class A{static set #x(v){this.y=v}static get #x(){return this.y}static{this.#x=8}static copy=this.#x}return A.copy===8}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem only_static_method :
    observe "function go(){class A{static #x(){return 7}static f(){return this.#x()}}return A.f()===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_inherited :
    observe "function go(){class A{static #x=4;static f(){return A.#x}}class B extends A{}return B.f()===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherited_method :
    observe "function go(){class A{#x=1;f(){return this.#x}}class B extends A{}return new B().f()===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem super_receiver :
    observe "function go(){class A{#x=2;get value(){return this.#x}}class B extends A{f(){return super.value}}return new B().f()===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem lost_parent :
    observe "function go(){class A{#x;constructor(){return {}}static f(o){return #x in o}}class B extends A{#x;static g(o){return #x in o}}const b=new B();return !A.f(b)&&B.g(b)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem wrong_receiver :
    observe "function go(){class A{#x;f(){return this.#x}}const a=new A();a.f.call({})}" =
      .done (.error .typeError) := by kernel_rfl

theorem detached_proto :
    observe "function go(){class A{#x=3;f(){return this.#x}}const a=new A();const f=a.f;Object.setPrototypeOf(a,null);return f.call(a)===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_inherit :
    observe "function go(){class A{#x;static f(o){return #x in o}}const a=new A();return !A.f(Object.create(a))}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_forge :
    observe "function go(){class A{#x;static f(o){return #x in o}}const o={'#x':1};Object.setPrototypeOf(o,A.prototype);return !A.f(o)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem public_private :
    observe "function go(){class A{#x=1;['#x']=2;f(){delete this['#x'];return this.#x===1&&!Object.hasOwn(this,'#x')}}return new A().f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_descriptor :
    observe "function go(){class A{#x=1}const a=new A();return Object.getOwnPropertyDescriptor(a,'#x')===undefined&&!Object.hasOwn(a,'#x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_copy :
    observe "function go(){class A{#x=1;val=2;static f(o){return #x in o}}const a=new A();const b=Object.assign({},a);return !A.f(b)&&b.val===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem sealed_stamp :
    observe "function go(){class A{constructor(o){return o}}class B extends A{#x=1;static f(o){o.#x=2;return o.#x}}const o=Object.preventExtensions({});new B(o);return B.f(o)===2&&!Object.isExtensible(o)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem stamp_array :
    observe "function go(){class A{constructor(o){return o}}class B extends A{#x;static f(o){return #x in o}}const o=[];new B(o);return B.f(o)&&o.length===0&&Array.isArray(o)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem stamp_callable :
    observe "function go(){class A{constructor(o){return o}}class B extends A{#x;static f(o){return #x in o}}const o=()=>1;new B(o);return B.f(o)&&o()===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem duplicate_stamp :
    observe "function go(){let n=0;class A{constructor(o){return o}}class B extends A{#x=++n;static f(o){return o.#x}}const o={};new B(o);try{new B(o)}catch{}return n===2&&B.f(o)===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem duplicate_method :
    observe "function go(){let n=0;class A{constructor(o){return o}}class B extends A{v=++n;#x(){}}const o={};new B(o);try{new B(o)}catch{}return n===1&&o.v===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem stamp_failure :
    observe "function go(){let n=0;class A{constructor(o){return o}}class B extends A{#x=++n;#y=(()=>{throw 4})();static f(o){return #x in o&&!(#y in o)}}const o={};try{new B(o)}catch{}return B.f(o)&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem early_private :
    observe "function go(){class A{}class B extends A{#x;constructor(){this.#x=1;super()}}new B()}" =
      .done (.error .referenceError) := by kernel_rfl

theorem initialized_private :
    observe "function go(){class A{}class B extends A{#x=4;constructor(){const read=()=>this.#x;super();this.n=read()}}return new B().n===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nested_capture :
    observe "function go(){class A{#x=3;f(){return class B{g(o){return o.#x}}}}const a=new A();const B=a.f();return new B().g(a)===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nested_shadow :
    observe "function go(){class A{#x;f(){return class B{g(o){return #x in o}#x}}}const a=new A();const B=a.f();const b=new B();return !b.g(a)&&b.g(b)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem outer_heritage :
    observe "function go(){class A{#p=class{};f(){return class B extends this.#p{#p=3;g(){return this.#p}}}}const B=new A().f();return new B().g()===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem computed_probe :
    observe "function go(){const a={};class C{[#x in a]=3;#x}return new C().false===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem arrow_escape :
    observe "function go(){class C{#x=7;f(){return ()=>this.#x}}const f=new C().f();return f.call({})===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem function_escape :
    observe "function go(){class C{#x=7;f(){return function(o){return o.#x}}}const c=new C();return c.f()(c)===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem private_keywords :
    observe "function go(){class A{#if=1;#static=2;#get=3;#await=4;f(){return this.#if+this.#static+this.#get+this.#await}}return new A().f()===10}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prototype_private :
    observe "function go(){class A{static #prototype=2;static get(){return A.#prototype}}return A.get()===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_private :
    observe "function go(){class A{#__proto__=3;f(){return this.#__proto__}}const a=new A();return a.f()===3&&Object.getPrototypeOf(a)===A.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_order :
    observe "function go(){let n=0;class A{static a=++n;static{this.b=++n}static c=++n}return A.a===1&&A.b===2&&A.c===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_before_field :
    observe "function go(){class A{static{this.before=#x in this;this.v=this.#m()}static #x;static #m(){return 3}static after=#x in this}return !A.before&&A.after&&A.v===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_super_block :
    observe "function go(){class A{static f(){return this}}class B extends A{static{this.x=super.f()}}return B.x===B}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_target :
    observe "function go(){class A{static{this.value=new.target}}return A.value===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_scope :
    observe "function go(){let x=2;class A{static{let x=1;this.f=()=>x}static{let x=3;this.g=()=>x}}return x===2&&A.f()===1&&A.g()===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_abort :
    observe "function go(){let n=0;try{class A{static{n++;throw 5}static a=++n}}catch(e){return e===5&&n===1}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_tdz :
    observe "function go(){let n=0;class C{static{try{this.a=x}catch{n++}let x=1}}return n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_return_ok :
    observe "function go(){class C{static{this.f=()=>{return 3}}}return C.f()===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_loop :
    observe "function go(){class C{static{let i=0;while(true){i++;if(i===2)break}this.n=i}}return C.n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem undeclared :
    observe "function go(){class A{f(o){return o.#x}}}" =
      .parsedError := by kernel_rfl

theorem outside_name :
    observe "function go(){class A{#x}return new A().#x}" =
      .parsedError := by kernel_rfl

theorem outside_probe :
    observe "function go(){class A{#x}return #x in new A()}" =
      .parsedError := by kernel_rfl

theorem inheritance_scope :
    observe "function go(){class A{#x}class B extends A{f(){return this.#x}}}" =
      .parsedError := by kernel_rfl

theorem heritage_scope :
    observe "function go(){class A extends this.#x{#x}}" =
      .parsedError := by kernel_rfl

theorem unreachable_scope :
    observe "function go(){return 1;class A{m(o){o.#x=1}}}" =
      .parsedError := by kernel_rfl

theorem duplicate_private :
    observe "function go(){class A{#x;#x}}" =
      .parsedError := by kernel_rfl

theorem duplicate_sides :
    observe "function go(){class A{#x;static #x}}" =
      .parsedError := by kernel_rfl

theorem duplicate_method_field :
    observe "function go(){class A{#x(){}#x}}" =
      .parsedError := by kernel_rfl

theorem duplicate_private_getter :
    observe "function go(){class A{get #x(){}get #x(){}}}" =
      .parsedError := by kernel_rfl

theorem duplicate_private_setter :
    observe "function go(){class A{set #x(a){}set #x(b){}}}" =
      .parsedError := by kernel_rfl

theorem triple_pair :
    observe "function go(){class A{get #x(){}set #x(a){}get #x(){}}}" =
      .parsedError := by kernel_rfl

theorem different_sides :
    observe "function go(){class A{get #x(){}static set #x(v){}}}" =
      .parsedError := by kernel_rfl

theorem private_constructor :
    observe "function go(){class A{#constructor}}" =
      .parsedError := by kernel_rfl

theorem private_constructor_method :
    observe "function go(){class A{static #constructor(){}}}" =
      .parsedError := by kernel_rfl

theorem private_delete :
    observe "function go(){class A{#x;f(){delete this.#x}}}" =
      .parsedError := by kernel_rfl

theorem wrapped_delete :
    observe "function go(){class A{#x;f(){delete (this.#x)}}}" =
      .parsedError := by kernel_rfl

theorem private_super :
    observe "function go(){class A{#x;f(){return super.#x}}}" =
      .parsedError := by kernel_rfl

theorem private_identifier :
    observe "function go(){class A{#x;f(){return #x}}}" =
      .parsedError := by kernel_rfl

theorem private_bracket :
    observe "function go(){class A{#x;f(){return this[#x]}}}" =
      .parsedError := by kernel_rfl

theorem private_key_object :
    observe "function go(){class A{#x;f(){return {#x:2}}}}" =
      .parsedError := by kernel_rfl

theorem private_bad_in :
    observe "function go(){class A{#x;f(){return #x + 1 in this}}}" =
      .parsedError := by kernel_rfl

theorem hash_space :
    observe "function go(){class A{# x}}" =
      .parsedError := by kernel_rfl

theorem private_digit :
    observe "function go(){class A{#2}}" =
      .parsedError := by kernel_rfl

theorem static_return :
    observe "function go(){class A{static{return}}}" =
      .parsedError := by kernel_rfl

theorem static_nested_return :
    observe "function go(){class A{static{if(false){return 1}}}}" =
      .parsedError := by kernel_rfl

theorem static_boundary :
    observe "function go(){while(true){class A{static{break}}}}" =
      .parsedError := by kernel_rfl

theorem static_continue :
    observe "function go(){while(true){class A{static{continue}}}}" =
      .parsedError := by kernel_rfl

theorem static_super_call :
    observe "function go(){class A{}class B extends A{static{super()}}}" =
      .parsedError := by kernel_rfl

theorem static_arguments :
    observe "function go(){class A{static{this.x=arguments}}}" =
      .parsedError := by kernel_rfl

theorem field_arguments :
    observe "function go(){class A{#x=arguments}}" =
      .parsedError := by kernel_rfl

theorem field_super_call :
    observe "function go(){class A{}class B extends A{#x=super()}}" =
      .parsedError := by kernel_rfl

end JsProof.Flow.PrivateInstallTests

#print axioms JsProof.Flow.PrivateInstallTests.shadow
#print axioms JsProof.Flow.PrivateInstallTests.sibling
#print axioms JsProof.Flow.PrivateInstallTests.static_sibling
#print axioms JsProof.Flow.PrivateInstallTests.static_pair
#print axioms JsProof.Flow.PrivateInstallTests.only_static_method
#print axioms JsProof.Flow.PrivateInstallTests.static_inherited
#print axioms JsProof.Flow.PrivateInstallTests.inherited_method
#print axioms JsProof.Flow.PrivateInstallTests.super_receiver
#print axioms JsProof.Flow.PrivateInstallTests.lost_parent
#print axioms JsProof.Flow.PrivateInstallTests.wrong_receiver
#print axioms JsProof.Flow.PrivateInstallTests.detached_proto
#print axioms JsProof.Flow.PrivateInstallTests.no_inherit
#print axioms JsProof.Flow.PrivateInstallTests.no_forge
#print axioms JsProof.Flow.PrivateInstallTests.public_private
#print axioms JsProof.Flow.PrivateInstallTests.no_descriptor
#print axioms JsProof.Flow.PrivateInstallTests.no_copy
#print axioms JsProof.Flow.PrivateInstallTests.sealed_stamp
#print axioms JsProof.Flow.PrivateInstallTests.stamp_array
#print axioms JsProof.Flow.PrivateInstallTests.stamp_callable
#print axioms JsProof.Flow.PrivateInstallTests.duplicate_stamp
#print axioms JsProof.Flow.PrivateInstallTests.duplicate_method
#print axioms JsProof.Flow.PrivateInstallTests.stamp_failure
#print axioms JsProof.Flow.PrivateInstallTests.early_private
#print axioms JsProof.Flow.PrivateInstallTests.initialized_private
#print axioms JsProof.Flow.PrivateInstallTests.nested_capture
#print axioms JsProof.Flow.PrivateInstallTests.nested_shadow
#print axioms JsProof.Flow.PrivateInstallTests.outer_heritage
#print axioms JsProof.Flow.PrivateInstallTests.computed_probe
#print axioms JsProof.Flow.PrivateInstallTests.arrow_escape
#print axioms JsProof.Flow.PrivateInstallTests.function_escape
#print axioms JsProof.Flow.PrivateInstallTests.private_keywords
#print axioms JsProof.Flow.PrivateInstallTests.prototype_private
#print axioms JsProof.Flow.PrivateInstallTests.proto_private
#print axioms JsProof.Flow.PrivateInstallTests.static_order
#print axioms JsProof.Flow.PrivateInstallTests.static_before_field
#print axioms JsProof.Flow.PrivateInstallTests.static_super_block
#print axioms JsProof.Flow.PrivateInstallTests.static_target
#print axioms JsProof.Flow.PrivateInstallTests.static_scope
#print axioms JsProof.Flow.PrivateInstallTests.static_abort
#print axioms JsProof.Flow.PrivateInstallTests.static_tdz
#print axioms JsProof.Flow.PrivateInstallTests.static_return_ok
#print axioms JsProof.Flow.PrivateInstallTests.static_loop
#print axioms JsProof.Flow.PrivateInstallTests.undeclared
#print axioms JsProof.Flow.PrivateInstallTests.outside_name
#print axioms JsProof.Flow.PrivateInstallTests.outside_probe
#print axioms JsProof.Flow.PrivateInstallTests.inheritance_scope
#print axioms JsProof.Flow.PrivateInstallTests.heritage_scope
#print axioms JsProof.Flow.PrivateInstallTests.unreachable_scope
#print axioms JsProof.Flow.PrivateInstallTests.duplicate_private
#print axioms JsProof.Flow.PrivateInstallTests.duplicate_sides
#print axioms JsProof.Flow.PrivateInstallTests.duplicate_method_field
#print axioms JsProof.Flow.PrivateInstallTests.duplicate_private_getter
#print axioms JsProof.Flow.PrivateInstallTests.duplicate_private_setter
#print axioms JsProof.Flow.PrivateInstallTests.triple_pair
#print axioms JsProof.Flow.PrivateInstallTests.different_sides
#print axioms JsProof.Flow.PrivateInstallTests.private_constructor
#print axioms JsProof.Flow.PrivateInstallTests.private_constructor_method
#print axioms JsProof.Flow.PrivateInstallTests.private_delete
#print axioms JsProof.Flow.PrivateInstallTests.wrapped_delete
#print axioms JsProof.Flow.PrivateInstallTests.private_super
#print axioms JsProof.Flow.PrivateInstallTests.private_identifier
#print axioms JsProof.Flow.PrivateInstallTests.private_bracket
#print axioms JsProof.Flow.PrivateInstallTests.private_key_object
#print axioms JsProof.Flow.PrivateInstallTests.private_bad_in
#print axioms JsProof.Flow.PrivateInstallTests.hash_space
#print axioms JsProof.Flow.PrivateInstallTests.private_digit
#print axioms JsProof.Flow.PrivateInstallTests.static_return
#print axioms JsProof.Flow.PrivateInstallTests.static_nested_return
#print axioms JsProof.Flow.PrivateInstallTests.static_boundary
#print axioms JsProof.Flow.PrivateInstallTests.static_continue
#print axioms JsProof.Flow.PrivateInstallTests.static_super_call
#print axioms JsProof.Flow.PrivateInstallTests.static_arguments
#print axioms JsProof.Flow.PrivateInstallTests.field_arguments
#print axioms JsProof.Flow.PrivateInstallTests.field_super_call
