import FlowSpecs
import Test262Reflexivity

/-! Observable bound metadata and prototype operations on callable proxies. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyBindTests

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

theorem bound :
    observe "function go(){const p=new Proxy(function f(x,y){return this.n+x+y},{});const b=p.bind({n:2},3);return b.length===1&&b.name==='bound f'&&b(4)===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherited_prototype :
    observe "function go(){const f=function(){};const p=new Proxy(f,{});const b=p.bind(null);return Object.getPrototypeOf(p)===Object.getPrototypeOf(f)&&Reflect.getPrototypeOf(b)===Object.getPrototypeOf(f)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem order :
    observe "function go(){let log='';const f=function g(a,b){};const p=new Proxy(f,{getPrototypeOf(t){log=log+'p';return null},getOwnPropertyDescriptor(t,k){log=log+'o';return Reflect.getOwnPropertyDescriptor(t,k)},get(t,k,r){log=log+k;return Reflect.get(t,k,r)}});const b=p.bind(null,1);return log==='bindpolengthname'&&b.length===1&&b.name==='bound g'&&Object.getPrototypeOf(b)===null}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem absent_length :
    observe "function go(){let log='';const f=function g(x,y){};const p=new Proxy(f,{get(t,k,r){log=log+k;return t[k]},getOwnPropertyDescriptor(t,k){return undefined}});const b=p.bind(null);return b.length===0&&b.name==='bound g'&&log==='bindname'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fresh_length :
    observe "function go(){const f=function g(){};const p=new Proxy(f,{get(t,k,r){if(k==='length')return 39/5;if(k==='name')return 'h';return t[k]}});const b=p.bind(null,2,3);return b.length===5&&b.name==='bound h'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem name_not_string :
    observe "function go(){const f=function g(){};const p=new Proxy(f,{get(t,k,r){if(k==='name')return 2;return t[k]}});return p.bind(null).name==='bound '}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem length_after_prototype :
    observe "function go(){const f=function g(a,b){};const p=new Proxy(f,{getPrototypeOf(t){delete t.length;return null}});const b=p.bind(null);return b.length===0&&b.name==='bound g'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem get_proto_abrupt :
    observe "function go(){let n=0;const f=function g(){};const p=new Proxy(f,{getPrototypeOf(){throw 1},getOwnPropertyDescriptor(){n=1}});try{p.bind(null)}catch(e){return e===1&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem get_own_abrupt :
    observe "function go(){let n=0;const f=function g(){};const p=new Proxy(f,{getOwnPropertyDescriptor(){throw 2},get(t,k){if(k==='name')n=1;return t[k]}});try{p.bind(null)}catch(e){return e===2&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoked_at_prototype :
    observe "function go(){const r=Proxy.revocable(function(){},{getPrototypeOf(){r.revoke();return null}});return r.proxy.bind(null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem revoked_at_length :
    observe "function go(){const r=Proxy.revocable(function f(){},{get(t,k){if(k==='length')r.revoke();return t[k]}});return r.proxy.bind(null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem revoked_bound :
    observe "function go(){const r=Proxy.revocable(function g(){},{});const b=r.proxy.bind(null);r.revoke();try{b()}catch{return typeof b==='function'&&b.name==='bound g'}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_apply :
    observe "function go(){const f=function f(a,b){};const p=new Proxy(f,{apply(t,r,a){return t===f&&r.x===2&&a.length===2&&a[0]===3&&a[1]===4}});return p.bind({x:2},3)(4)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nonconstructor_bound :
    observe "function go(){const f=(n)=>n;const p=new Proxy(f,{construct(){return {}}});const b=p.bind(null);return new b()}" =
      .done (.error .typeError) := by kernel_rfl

theorem constructor_bound :
    observe "function go(){const p=new Proxy(class C{constructor(){this.t=new.target}},{});const b=p.bind(null);return new b().t===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem override_proto :
    observe "function go(){const q={marker:2};const f=function(){};const p=new Proxy(f,{getPrototypeOf(){return q}});const b=p.bind(null);return b.marker===2&&Object.getPrototypeOf(b)===q}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem parent_call :
    observe "function go(){const q={call(){return 3}};const p=new Proxy(function(){},{getPrototypeOf(){return q}});const b=p.bind(null);return b.call()===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem parentless_call :
    observe "function go(){const p=new Proxy(function(){return 1},{getPrototypeOf(){return null}});const b=p.bind(null);return b.call===undefined&&b()===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem two_phase :
    observe "function go(){let n=0;const p=new Proxy((a,b)=>0,{apply(t,r,a){n=n+1;return a[0]+a[1]}});const b=p.bind(null,4);return n===0&&b(5)===9&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem descriptor_frozen :
    observe "function go(){const f=function(x){};Object.defineProperty(f,'length',{configurable:false});const p=new Proxy(f,{getOwnPropertyDescriptor(){return undefined}});return p.bind(null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem proxy_function_descriptor :
    observe "function go(){const p=new Proxy(f,{});const l=Reflect.getOwnPropertyDescriptor(p,'length');const n=Reflect.getOwnPropertyDescriptor(p,'name');return l.value===1&&n.value==='f'&&!l.enumerable&&!n.writable&&n.configurable}function f(x){}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem module_bind :
    observe "function go(){const p=new Proxy(f,{});const b=p.bind(5,3);return b.name==='bound f'&&b.length===1&&b(2)===10}function f(a,b){return this+a+b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prototype_trap :
    observe "function go(){const f=function g(){};const q={};const p=new Proxy(f,{getPrototypeOf(){return q}});Object.preventExtensions(f);return p.bind(null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem static_no_inference :
    observe "function go(){const a=()=>0;const b=function(){};const p=Object.getPrototypeOf(a);return p===Reflect.getPrototypeOf(b)&&p.call(null)===undefined&&typeof p==='function'}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ProxyBindTests

#print axioms JsProof.Flow.ProxyBindTests.bound
#print axioms JsProof.Flow.ProxyBindTests.inherited_prototype
#print axioms JsProof.Flow.ProxyBindTests.order
#print axioms JsProof.Flow.ProxyBindTests.absent_length
#print axioms JsProof.Flow.ProxyBindTests.fresh_length
#print axioms JsProof.Flow.ProxyBindTests.name_not_string
#print axioms JsProof.Flow.ProxyBindTests.length_after_prototype
#print axioms JsProof.Flow.ProxyBindTests.get_proto_abrupt
#print axioms JsProof.Flow.ProxyBindTests.get_own_abrupt
#print axioms JsProof.Flow.ProxyBindTests.revoked_at_prototype
#print axioms JsProof.Flow.ProxyBindTests.revoked_at_length
#print axioms JsProof.Flow.ProxyBindTests.revoked_bound
#print axioms JsProof.Flow.ProxyBindTests.bound_apply
#print axioms JsProof.Flow.ProxyBindTests.nonconstructor_bound
#print axioms JsProof.Flow.ProxyBindTests.constructor_bound
#print axioms JsProof.Flow.ProxyBindTests.override_proto
#print axioms JsProof.Flow.ProxyBindTests.parent_call
#print axioms JsProof.Flow.ProxyBindTests.parentless_call
#print axioms JsProof.Flow.ProxyBindTests.two_phase
#print axioms JsProof.Flow.ProxyBindTests.descriptor_frozen
#print axioms JsProof.Flow.ProxyBindTests.proxy_function_descriptor
#print axioms JsProof.Flow.ProxyBindTests.module_bind
#print axioms JsProof.Flow.ProxyBindTests.prototype_trap
#print axioms JsProof.Flow.ProxyBindTests.static_no_inference
