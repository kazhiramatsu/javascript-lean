import FlowSpecs
import Test262Reflexivity

/-! Membership, primitive rejection, bound targets and Symbol.hasInstance identity. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.InstanceTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 2000 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem instance_function_decl :
    observe "function go(){return Object.create(go.prototype) instanceof go}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_class :
    observe "function go(){class A{}class B extends A{}const b=new B();return b instanceof A&&b instanceof B&&!(A instanceof B)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_proto :
    observe "function go(){const f=function(){};const o=new f();f.prototype={};return !(o instanceof f)&&new f() instanceof f}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_primitive :
    observe "function go(){const f=()=>1;return !(0 instanceof f)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_invalid :
    observe "function go(){const f=()=>1;return {} instanceof f}" =
      .done (.error .typeError) := by kernel_rfl

theorem instance_no_method :
    observe "function go(){return undefined instanceof {}}" =
      .done (.error .typeError) := by kernel_rfl

theorem instance_symbol_key :
    observe "function go(){const a={[Symbol.hasInstance](x){return x}};return 1 instanceof a&&!(0 instanceof a)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_symbol_name :
    observe "function go(){return typeof Symbol.hasInstance==='symbol'&&Symbol.hasInstance===Symbol['hasInstance']}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_borrow_proto :
    observe "function go(){const fp=Object.getPrototypeOf(go);return fp[Symbol.hasInstance].call(go,Object.create(go.prototype))}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_bound :
    observe "function go(){const a=function(){};const b=a.bind(null);return new b() instanceof b&&new b() instanceof a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_bound_left :
    observe "function go(){class A{static [Symbol.hasInstance](v){return v===3}}const b=A.bind(null);return 3 instanceof b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_handler :
    observe "function go(){class A{}let n=0;const p=new Proxy(A,{get(t,k,r){n=n+1;return Reflect.get(t,k,r)}});const a=new A();return a instanceof p&&n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_handler_proto :
    observe "function go(){class A{}let n=0;const p=new Proxy({},{getPrototypeOf(){n=n+1;return A.prototype}});return p instanceof A&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_arrow_proto :
    observe "function go(){const a=()=>1;const x={};return x instanceof a}" =
      .done (.error .typeError) := by kernel_rfl

theorem instance_local :
    observe "function go(){const Symbol={hasInstance:5};return Symbol.hasInstance===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_locked :
    observe "function go(){return delete Symbol.hasInstance}" =
      .done (.error .typeError) := by kernel_rfl

theorem instance_array_prototype :
    observe "function go(){const F=function(){};F.prototype=Object.getPrototypeOf([]);return [] instanceof F&&!(F.prototype instanceof F)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_primitive_fallback :
    observe "function go(){const F=function(){};F.prototype=1;return !(true instanceof F)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_bad_prototype :
    observe "function go(){const F=function(){};F.prototype=null;return {} instanceof F}" =
      .done (.error .typeError) := by kernel_rfl

theorem instance_bad_right :
    observe "function go(){return false instanceof null}" =
      .done (.error .typeError) := by kernel_rfl

theorem instance_bad_symbol :
    observe "function go(){return {} instanceof {[Symbol.hasInstance]:1}}" =
      .done (.error .typeError) := by kernel_rfl

theorem instance_null_method :
    observe "function go(){return {} instanceof {[Symbol.hasInstance]:null}}" =
      .done (.error .typeError) := by kernel_rfl

theorem instance_undef_method :
    observe "function go(){const F=function(){};Object.defineProperty(F,Symbol.hasInstance,{value:undefined});return new F() instanceof F}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_null_callable :
    observe "function go(){class A{static [Symbol.hasInstance]=null}return new A() instanceof A}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_truth_object :
    observe "function go(){return null instanceof {[Symbol.hasInstance](){return {}}}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_false_result :
    observe "function go(){const C={[Symbol.hasInstance](){}};return !(1 instanceof C)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_has_name :
    observe "function go(){const f=Object.getPrototypeOf(go)[Symbol.hasInstance];return f.name==='[Symbol.hasInstance]'&&f.length===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_has_key :
    observe "function go(){return Symbol.hasInstance in go}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_symbol_immutable :
    observe "function go(){const a=()=>1;a[Symbol.hasInstance]=()=>true}" =
      .done (.error .typeError) := by kernel_rfl

theorem instance_key_locked :
    observe "function go(){Symbol.hasInstance=1}" =
      .done (.error .typeError) := by kernel_rfl

theorem instance_delete_key :
    observe "function go(){return delete Symbol['hasInstance']}" =
      .done (.error .typeError) := by kernel_rfl

theorem instance_symbol_shadow_delete :
    observe "function go(){const Symbol={hasInstance:1};return delete Symbol.hasInstance&&!('hasInstance' in Symbol)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_symbol_shadow_call :
    observe "function go(){const Symbol={hasInstance(){return this}};return Symbol.hasInstance()===Symbol}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_symbol_shadow_get :
    observe "function go(){let n=0;const Symbol={get hasInstance(){n=n+1;return 3}};return Symbol['hasInstance']===3&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_symbol_tdz :
    observe "function go(){try{const a=Symbol.hasInstance;let Symbol={}}catch{return true}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_constructor_noncallable :
    observe "function go(){const m=go[Symbol.hasInstance];return !m.call({},Object.create(go.prototype))}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_primitive_receiver :
    observe "function go(){return !go[Symbol.hasInstance].call(42,{})}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_frozen_symbol :
    observe "function go(){class A{static [Symbol.hasInstance](x){return true}}return Object.hasOwn(A,Symbol.hasInstance)&&5 instanceof A}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_for_initializer :
    observe "function go(){const a=function(){};for(let f=new a() instanceof a;f;){return f}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_instanceof_property :
    observe "function go(){const p={instanceof:2};return p.instanceof===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_compare_order :
    observe "function go(){const a={[Symbol.hasInstance](v){return v===6}};return 4+2 instanceof a===true}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_assoc :
    observe "function go(){const a={[Symbol.hasInstance](v){return v===true}};return Object.create(go.prototype) instanceof go instanceof a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_short_circuit :
    observe "function go(){return true||{} instanceof 1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem instance_reserved :
    observe "function go(){let instanceof=1;return true}" =
      .parsedError := by kernel_rfl

end JsProof.Flow.InstanceTests

#print axioms JsProof.Flow.InstanceTests.instance_function_decl
#print axioms JsProof.Flow.InstanceTests.instance_class
#print axioms JsProof.Flow.InstanceTests.instance_proto
#print axioms JsProof.Flow.InstanceTests.instance_primitive
#print axioms JsProof.Flow.InstanceTests.instance_invalid
#print axioms JsProof.Flow.InstanceTests.instance_no_method
#print axioms JsProof.Flow.InstanceTests.instance_symbol_key
#print axioms JsProof.Flow.InstanceTests.instance_symbol_name
#print axioms JsProof.Flow.InstanceTests.instance_borrow_proto
#print axioms JsProof.Flow.InstanceTests.instance_bound
#print axioms JsProof.Flow.InstanceTests.instance_bound_left
#print axioms JsProof.Flow.InstanceTests.instance_handler
#print axioms JsProof.Flow.InstanceTests.instance_handler_proto
#print axioms JsProof.Flow.InstanceTests.instance_arrow_proto
#print axioms JsProof.Flow.InstanceTests.instance_local
#print axioms JsProof.Flow.InstanceTests.instance_locked
#print axioms JsProof.Flow.InstanceTests.instance_array_prototype
#print axioms JsProof.Flow.InstanceTests.instance_primitive_fallback
#print axioms JsProof.Flow.InstanceTests.instance_bad_prototype
#print axioms JsProof.Flow.InstanceTests.instance_bad_right
#print axioms JsProof.Flow.InstanceTests.instance_bad_symbol
#print axioms JsProof.Flow.InstanceTests.instance_null_method
#print axioms JsProof.Flow.InstanceTests.instance_undef_method
#print axioms JsProof.Flow.InstanceTests.instance_null_callable
#print axioms JsProof.Flow.InstanceTests.instance_truth_object
#print axioms JsProof.Flow.InstanceTests.instance_false_result
#print axioms JsProof.Flow.InstanceTests.instance_has_name
#print axioms JsProof.Flow.InstanceTests.instance_has_key
#print axioms JsProof.Flow.InstanceTests.instance_symbol_immutable
#print axioms JsProof.Flow.InstanceTests.instance_key_locked
#print axioms JsProof.Flow.InstanceTests.instance_delete_key
#print axioms JsProof.Flow.InstanceTests.instance_symbol_shadow_delete
#print axioms JsProof.Flow.InstanceTests.instance_symbol_shadow_call
#print axioms JsProof.Flow.InstanceTests.instance_symbol_shadow_get
#print axioms JsProof.Flow.InstanceTests.instance_symbol_tdz
#print axioms JsProof.Flow.InstanceTests.instance_constructor_noncallable
#print axioms JsProof.Flow.InstanceTests.instance_primitive_receiver
#print axioms JsProof.Flow.InstanceTests.instance_frozen_symbol
#print axioms JsProof.Flow.InstanceTests.instance_for_initializer
#print axioms JsProof.Flow.InstanceTests.instance_instanceof_property
#print axioms JsProof.Flow.InstanceTests.instance_compare_order
#print axioms JsProof.Flow.InstanceTests.instance_assoc
#print axioms JsProof.Flow.InstanceTests.instance_short_circuit
#print axioms JsProof.Flow.InstanceTests.instance_reserved
