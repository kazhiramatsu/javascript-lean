import FlowSpecs
import Test262Reflexivity

/-! Both operands, method selection, custom calls and effectful prototype walks. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.InstanceTrapTests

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

theorem symbol_getter :
    observe "function go(){let n=0;const a={get [Symbol.hasInstance](){n=n+1;return function(v){return this===a&&v===7}}};return 7 instanceof a&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem symbol_method_inherited :
    observe "function go(){class A{static [Symbol.hasInstance](x){return this===B}}class B extends A{}return 0 instanceof B&&!(0 instanceof A)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prototype_changed :
    observe "function go(){const F=function(){};const p=new Proxy(F,{get(t,k,r){if(k===Symbol.hasInstance){t.prototype={};return null}return Reflect.get(t,k,r)}});const o=new F();return !(o instanceof p)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem effect_before_get :
    observe "function go(){let a='';const f=()=>{a=a+'1';return 2};const g=()=>{a=a+'2';return {get [Symbol.hasInstance](){a=a+'3';return v=>{a=a+'4';return v}}}};return f() instanceof g()&&a==='1234'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem throw_before_method :
    observe "function go(){let n=0;const a=()=>{throw 4};const b=()=>{n=1;return null};try{a() instanceof b()}catch(e){return e===4&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem throw_after_lhs :
    observe "function go(){let n=0;const a=()=>{n=1;return {}};const b=()=>{throw 5};try{a() instanceof b()}catch(e){return e===5&&n===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem throw_getter :
    observe "function go(){const e={};let n=0;const a={get [Symbol.hasInstance](){n=3;throw e}};try{1 instanceof a}catch(v){return v===e&&n===3}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem throw_method :
    observe "function go(){const e={};const a={[Symbol.hasInstance](){throw e}};try{1 instanceof a}catch(v){return v===e}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_chain :
    observe "function go(){const a=function(){};const f=a.bind({}).bind(null);Object.defineProperty(a,Symbol.hasInstance,{value(v){return this===a&&v===0}});return 0 instanceof f}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_shadow :
    observe "function go(){const a=function(){};const f=a.bind({});Object.defineProperty(f,Symbol.hasInstance,{value(v){return this===f&&v===4}});return 4 instanceof f&&!(4 instanceof a)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_not_preloaded :
    observe "function go(){const a=function(){};const f=a.bind({});let n=0;Object.defineProperty(a,Symbol.hasInstance,{get(){n=n+1;return ()=>n===1}});return 4 instanceof f&&!(4 instanceof f)&&n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proxy_both :
    observe "function go(){class A{}let x='';const a=new Proxy(A,{get(t,k,r){x=x+(k===Symbol.hasInstance?'s':'p');return Reflect.get(t,k,r)}});const o=new Proxy({},{getPrototypeOf(t){x=x+'g';return A.prototype}});return o instanceof a&&x==='spg'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proxy_uncallable :
    observe "function go(){const p=new Proxy({},{get(t,k,r){return function(v){return k===Symbol.hasInstance&&r===p&&this===p&&v===null}}});return null instanceof p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proxy_invalid_method :
    observe "function go(){const p=new Proxy({},{get(t,k,r){return {}}});return 3 instanceof p}" =
      .done (.error .typeError) := by kernel_rfl

theorem prototype_invalid_trap :
    observe "function go(){const p=new Proxy({},{getPrototypeOf(){return 1}});return p instanceof go}" =
      .done (.error .typeError) := by kernel_rfl

theorem traps_closed :
    observe "function go(){class A{}const p=new Proxy(Object.preventExtensions({}),{getPrototypeOf(){return A.prototype}});return p instanceof A}" =
      .done (.error .typeError) := by kernel_rfl

theorem traps_same :
    observe "function go(){class A{}const p=new Proxy(Object.preventExtensions(new A()),{getPrototypeOf(){return A.prototype}});return p instanceof A}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_next :
    observe "function go(){class A{}const p=new Proxy({},{getPrototypeOf(){return new A()}});return p instanceof A}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_terminates :
    observe "function go(){class A{}let n=0;const p=new Proxy({},{getPrototypeOf(){n=n+1;return n<5?p:A.prototype}});return p instanceof A&&n===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_null :
    observe "function go(){class A{}const p=new Proxy(new A(),{getPrototypeOf(){return null}});return !(p instanceof A)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_throws :
    observe "function go(){class A{}let n=0;const p=new Proxy({},{getPrototypeOf(){n=n+1;throw 8}});try{p instanceof A}catch(e){return n===1&&e===8}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem primitive_skips_proto :
    observe "function go(){const p=new Proxy(go,{get(t,k,r){if(k==='prototype')throw 1;return Reflect.get(t,k,r)}});return !(3 instanceof p)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_read_throws :
    observe "function go(){const p=new Proxy(go,{get(t,k,r){if(k==='prototype')throw 1;return Reflect.get(t,k,r)}});try{({}) instanceof p}catch(e){return e===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoke_during_get :
    observe "function go(){const a=Proxy.revocable(go,{get(t,k,r){a.revoke();return null}});return {} instanceof a.proxy}" =
      .done (.error .typeError) := by kernel_rfl

theorem revoked_right :
    observe "function go(){const a=Proxy.revocable(go,{});a.revoke();return null instanceof a.proxy}" =
      .done (.error .typeError) := by kernel_rfl

theorem revoked_left :
    observe "function go(){const a=Proxy.revocable({},{});a.revoke();return a.proxy instanceof go}" =
      .done (.error .typeError) := by kernel_rfl

theorem trap_function :
    observe "function go(){const f=new Proxy(()=>true,{apply(t,r,args){return r===a&&args.length===1&&args[0]===12}});const a={[Symbol.hasInstance]:f};return 12 instanceof a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nonconfigurable_key :
    observe "function go(){const fp=Object.getPrototypeOf(go);const p=new Proxy(fp,{get(){return ()=>true}});return 1 instanceof p}" =
      .done (.error .typeError) := by kernel_rfl

theorem changed_symbol :
    observe "function go(){const obj={[Symbol.hasInstance](v){return false}};const x={__proto__:obj};const p=Object.create(x);x[Symbol.hasInstance]=()=>true;return 'foo' instanceof p}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.InstanceTrapTests

#print axioms JsProof.Flow.InstanceTrapTests.symbol_getter
#print axioms JsProof.Flow.InstanceTrapTests.symbol_method_inherited
#print axioms JsProof.Flow.InstanceTrapTests.prototype_changed
#print axioms JsProof.Flow.InstanceTrapTests.effect_before_get
#print axioms JsProof.Flow.InstanceTrapTests.throw_before_method
#print axioms JsProof.Flow.InstanceTrapTests.throw_after_lhs
#print axioms JsProof.Flow.InstanceTrapTests.throw_getter
#print axioms JsProof.Flow.InstanceTrapTests.throw_method
#print axioms JsProof.Flow.InstanceTrapTests.bound_chain
#print axioms JsProof.Flow.InstanceTrapTests.bound_shadow
#print axioms JsProof.Flow.InstanceTrapTests.getter_not_preloaded
#print axioms JsProof.Flow.InstanceTrapTests.proxy_both
#print axioms JsProof.Flow.InstanceTrapTests.proxy_uncallable
#print axioms JsProof.Flow.InstanceTrapTests.proxy_invalid_method
#print axioms JsProof.Flow.InstanceTrapTests.prototype_invalid_trap
#print axioms JsProof.Flow.InstanceTrapTests.traps_closed
#print axioms JsProof.Flow.InstanceTrapTests.traps_same
#print axioms JsProof.Flow.InstanceTrapTests.proto_next
#print axioms JsProof.Flow.InstanceTrapTests.proto_terminates
#print axioms JsProof.Flow.InstanceTrapTests.proto_null
#print axioms JsProof.Flow.InstanceTrapTests.proto_throws
#print axioms JsProof.Flow.InstanceTrapTests.primitive_skips_proto
#print axioms JsProof.Flow.InstanceTrapTests.proto_read_throws
#print axioms JsProof.Flow.InstanceTrapTests.revoke_during_get
#print axioms JsProof.Flow.InstanceTrapTests.revoked_right
#print axioms JsProof.Flow.InstanceTrapTests.revoked_left
#print axioms JsProof.Flow.InstanceTrapTests.trap_function
#print axioms JsProof.Flow.InstanceTrapTests.nonconfigurable_key
#print axioms JsProof.Flow.InstanceTrapTests.changed_symbol
