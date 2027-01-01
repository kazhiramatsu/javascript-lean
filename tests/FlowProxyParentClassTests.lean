import FlowSpecs
import Test262Reflexivity

/-! Inherited static members, super, construction, descriptor conversion and indexed reads. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyParentClassTests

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

theorem class_static_read :
    observe "function go(){class A{static x=3}const p=new Proxy(A,{get(t,k,r){if(k==='x')return r;return t[k]}});class D extends p{}return D.x===D}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_static_inherit :
    observe "function go(){class A{static x=3}const p=new Proxy(A,{});class D extends p{}return D.x===3&&'x' in D&&Object.getPrototypeOf(D)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_static_write :
    observe "function go(){let got;class A{}const p=new Proxy(A,{set(t,k,v,r){got=r;return true}});class D extends p{}D.x=1;return got===D&&!Object.hasOwn(D,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_static_method :
    observe "function go(){class A{static f(){return this}}const p=new Proxy(A,{});class D extends p{}return D.f()===D}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_static_getter :
    observe "function go(){class A{static get value(){return this.name}}const p=new Proxy(A,{});class D extends p{}return D.value==='D'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_static_call :
    observe "function go(){let count=0;class A{}const p=new Proxy(A,{get(t,k,r){if(k==='call'){count=count+1;return ()=>true}return t[k]}});class D extends p{}return D.call()&&count===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_static_super :
    observe "function go(){class A{static x=3}const p=new Proxy(A,{get(t,k,r){if(k==='x')return r;return t[k]}});class D extends p{static get(){return super.x}}return D.get()===D}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_static_brand :
    observe "function go(){class A{static #x=9;static read(){return this.#x}}const p=new Proxy(A,{});class D extends p{}try{D.read()}catch{return A.read()===9}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_static_shadow :
    observe "function go(){let n=0;class A{}const p=new Proxy(A,{get(t,k,r){if(k==='x')n=n+1;return t[k]}});class D extends p{static x=7}return D.x===7&&n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem parent_before_super :
    observe "function go(){const p=new Proxy({},{get(t,k,r){return r}});class B{}Object.setPrototypeOf(B.prototype,p);class C extends B{m(){return super.x}}const c=new C();return c.m()===c}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem parent_before_super_set :
    observe "function go(){let r;const p=new Proxy({},{set(t,k,v,o){r=o;return true}});class B{}Object.setPrototypeOf(B.prototype,p);class C extends B{m(){super.x=3}}const c=new C();c.m();return r===c}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_proto_change :
    observe "function go(){const p=new Proxy({},{get(t,k,r){return r}});const a={m(){return super.x}};Object.setPrototypeOf(a,p);const b={};return a.m.call(b)===b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem constructed_proxy_proto :
    observe "function go(){const C=function(){};const p=new Proxy({x:3},{});C.prototype=p;const o=new C();return o.x===3&&Object.getPrototypeOf(o)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem derived_proxy_proto :
    observe "function go(){const C=function(){};const p=new Proxy({x:3},{});C.prototype=p;class D extends C{}const o=new D();return o.x===3&&Object.getPrototypeOf(D.prototype)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem derived_revoke :
    observe "function go(){class A{}const r=Proxy.revocable(A,{});class D extends r.proxy{}r.revoke();return new D()}" =
      .done (.error .typeError) := by kernel_rfl

theorem proxy_new_target_proto :
    observe "function go(){const C=function(){};const p=new Proxy({x:3},{});const q=new Proxy(C,{get(t,k,r){return p}});const o=Reflect.construct(C,[],q);return o.x===3&&Object.getPrototypeOf(o)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem field_before_setter :
    observe "function go(){const p=new Proxy({},{set(){throw 3}});class B{}Object.setPrototypeOf(B.prototype,p);class D extends B{x=4}return new D().x===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem new_proxy_parent_read :
    observe "function go(){const p=new Proxy({},{get(t,k,r){return r}});class A{get value(){return this.x}}Object.setPrototypeOf(A.prototype,p);const a=new A();return a.value===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_parent :
    observe "function go(){const parent=new Proxy({},{get(t,k,r){return r}});const t=new Proxy(function(){},{getPrototypeOf(){return parent}});const b=t.bind(null);return b.x===b&&Object.getPrototypeOf(b)===parent}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoked_holder :
    observe "function go(){class A{}const r=Proxy.revocable(A,{});class B extends r.proxy{static x=2}r.revoke();try{B.q}catch{return B.x===2&&Object.getPrototypeOf(B)===r.proxy}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_rechecks :
    observe "function go(){let trace='';const p=new Proxy({},{has(t,k){trace=trace+k+'/';if(k==='value'){Object.setPrototypeOf(d,{value:8});return true}return false},get(t,k,r){if(k==='value'&&r===d){trace=trace+'get';return 9}throw 1}});const d=Object.create(p);const o={};Object.defineProperty(o,'x',d);if(trace==='enumerable/configurable/value/'&&o.x===8)return 8;if(trace==='enumerable/configurable/value/get'&&o.x===9)return 9;return 0}" =
      .done (.ok (num 8)) := by kernel_rfl

theorem descriptor_overrides :
    observe "function go(){let n=0;const p=new Proxy({},{has(t,k){n=n+1;return false}});const d={__proto__:p,value:9};const o={};Reflect.defineProperty(o,'x',d);return o.x===9&&n===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem descriptor_throws :
    observe "function go(){const p=new Proxy({},{has(){throw 7}});const o={};try{Object.defineProperty(o,'x',Object.create(p))}catch(e){return e===7&&!Object.hasOwn(o,'x')}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem map_inherited :
    observe "function go(){let log='';const p=new Proxy({0:5},{has(t,k){log=log+'h';return k==='0'},get(t,k,r){log=log+'g';return t[k]}});const a={__proto__:p,length:2};const b=[].map.call(a,x=>x+1);return b[0]===6&&!(1 in b)&&log==='hgh'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_custom_constructor :
    observe "function go(){let n=0;const p=new Proxy({},{get(t,k,r){if(k==='constructor')n=n+1;return undefined}});const a=[2];Object.setPrototypeOf(a,p);const b=[].map.call(a,x=>x+1);return n===1&&b[0]===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem index_getter_recheck :
    observe "function go(){const p=new Proxy({},{has(t,k){Object.setPrototypeOf(a,{0:7});return true},get(){throw 1}});const a={__proto__:p,length:1};return [].map.call(a,x=>x)[0]===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem new_target_class :
    observe "function go(){const a=new Proxy({x:2},{});const f=function(){};f.prototype=a;const p=new Proxy(f,{});class D extends p{}return new D().x===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem first_link_only :
    observe "function go(){let n=0;const parent=new Proxy({},{get(){n=n+1;return 5}});const t=Object.create(parent);const p=new Proxy(t,{get(){return 9}});class B{}Object.setPrototypeOf(B.prototype,p);return new B().x===9&&n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ProxyParentClassTests

#print axioms JsProof.Flow.ProxyParentClassTests.class_static_read
#print axioms JsProof.Flow.ProxyParentClassTests.class_static_inherit
#print axioms JsProof.Flow.ProxyParentClassTests.class_static_write
#print axioms JsProof.Flow.ProxyParentClassTests.class_static_method
#print axioms JsProof.Flow.ProxyParentClassTests.class_static_getter
#print axioms JsProof.Flow.ProxyParentClassTests.class_static_call
#print axioms JsProof.Flow.ProxyParentClassTests.class_static_super
#print axioms JsProof.Flow.ProxyParentClassTests.class_static_brand
#print axioms JsProof.Flow.ProxyParentClassTests.class_static_shadow
#print axioms JsProof.Flow.ProxyParentClassTests.parent_before_super
#print axioms JsProof.Flow.ProxyParentClassTests.parent_before_super_set
#print axioms JsProof.Flow.ProxyParentClassTests.method_proto_change
#print axioms JsProof.Flow.ProxyParentClassTests.constructed_proxy_proto
#print axioms JsProof.Flow.ProxyParentClassTests.derived_proxy_proto
#print axioms JsProof.Flow.ProxyParentClassTests.derived_revoke
#print axioms JsProof.Flow.ProxyParentClassTests.proxy_new_target_proto
#print axioms JsProof.Flow.ProxyParentClassTests.field_before_setter
#print axioms JsProof.Flow.ProxyParentClassTests.new_proxy_parent_read
#print axioms JsProof.Flow.ProxyParentClassTests.bound_parent
#print axioms JsProof.Flow.ProxyParentClassTests.revoked_holder
#print axioms JsProof.Flow.ProxyParentClassTests.getter_rechecks
#print axioms JsProof.Flow.ProxyParentClassTests.descriptor_overrides
#print axioms JsProof.Flow.ProxyParentClassTests.descriptor_throws
#print axioms JsProof.Flow.ProxyParentClassTests.map_inherited
#print axioms JsProof.Flow.ProxyParentClassTests.array_custom_constructor
#print axioms JsProof.Flow.ProxyParentClassTests.index_getter_recheck
#print axioms JsProof.Flow.ProxyParentClassTests.new_target_class
#print axioms JsProof.Flow.ProxyParentClassTests.first_link_only
