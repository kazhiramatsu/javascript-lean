import FlowSpecs
import Test262Reflexivity

/-! Construction, bound wrappers, classes, new.target and abrupt completion. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyConstructTests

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

theorem construct_args :
    observe "function go(){const p=new Proxy(function(x){this.x=x},{});const o=new p(8);return o.x===8&&Object.getPrototypeOf(o)===p.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_nt :
    observe "function go(){const p=new Proxy(function(){this.t=new.target},{});return new p().t===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_trap :
    observe "function go(){const fn=function F(){};const h={construct(t,a,n){a[2]=0;return {ok:this===h&&t===fn&&n===p&&a.length===3&&a[0]===9}}};const p=new Proxy(fn,h);return new p(9).ok}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_notCtor :
    observe "function go(){let i=0;const p=new Proxy(()=>1,{get construct(){i=1;return null}});try{new p(i=2)}catch{return i===2}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_result :
    observe "function go(){let x=0;const p=new Proxy(class C{},{construct(){x=4;return 3}});try{new p()}catch{return x===4}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_classCall :
    observe "function go(){class C{}const p=new Proxy(C,{apply(){return true}});return p()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_classNew :
    observe "function go(){class C{x=1;constructor(){this.t=new.target}}const p=new Proxy(C,{});const o=new p();return o.x===1&&o.t===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_reflect :
    observe "function go(){const p=new Proxy(function(){},{construct(t,a,n){return {q:n===F&&a[0]===7}}});const F=function(){};return Reflect.construct(p,[7],F).q}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_revoke :
    observe "function go(){const r=Proxy.revocable(function(){},{});r.revoke();let y=0;try{Reflect.construct(r.proxy,{get length(){y=1;return 0}})}catch{return y===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_bind :
    observe "function go(){const C=function(x,y){this.n=x+y;this.t=new.target};const p=new Proxy(C,{});const b=p.bind(null,4);const o=new b(5);return o.t===p&&o.n===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem new_after_get :
    observe "function go(){let n=0;const p=new Proxy(function(){this.n=n},{get construct(){n=n+1;return undefined}});return new p(n=3).n===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem trap_not_method :
    observe "function go(){const p=new Proxy(function(){},{construct:false});return new p()}" =
      .done (.error .typeError) := by kernel_rfl

theorem trap_primitive :
    observe "function go(){const p=new Proxy(function(){},{construct(){return null}});return new p()}" =
      .done (.error .typeError) := by kernel_rfl

theorem trap_returns_function :
    observe "function go(){const f=()=>true;const p=new Proxy(function(){},{construct(){return f}});return new p()===f}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem trap_returns_proxy :
    observe "function go(){const p=new Proxy(function(){},{construct(t,a,n){return n}});return new p()===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_allocation_read :
    observe "function go(){let n=0;const p=new Proxy(function(){},{get(){n=1;throw 0},construct(){return {}}});const o=new p();return n===0&&o!==p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_getter :
    observe "function go(){const expected={};const f=function(){};const p=new Proxy(f,{get(t,k,r){if(k==='prototype'&&r===p)return expected;throw 1}});return Object.getPrototypeOf(new p())===expected}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_prototype_frozen :
    observe "function go(){class A{}const p=new Proxy(A,{get(){return {}}});return new p()}" =
      .done (.error .typeError) := by kernel_rfl

theorem fallback_proto :
    observe "function go(){const expected={};const f=function(){};let p=new Proxy(f,{get construct(){f.prototype=expected;return null}});return Object.getPrototypeOf(new p())===expected}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem new_target_trap :
    observe "function go(){let n=0;const t=function(){this.nt=new.target};const ctor=new Proxy(t,{construct(f,a,x){return Reflect.construct(f,a,x)}});const fake=new Proxy(t,{get(o,k,r){n=n+1;return o.prototype}});const obj=Reflect.construct(ctor,[],fake);return n===1&&obj.nt===fake&&Object.getPrototypeOf(obj)===t.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem new_target_order :
    observe "function go(){let n=0;const p=new Proxy(function(){},{get construct(){n=1;return null}});try{Reflect.construct(p,{get length(){n=2;return 0}},()=>{})}catch{return n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem checked_before_args :
    observe "function go(){let n=0;const p=new Proxy(()=>1,{get construct(){n=1}});try{Reflect.construct(p,{get length(){n=2;return 0}})}catch{return n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoked_new_target :
    observe "function go(){const r=Proxy.revocable(function(){},{});r.revoke();const t=new Proxy(class A{},{construct(f,a,n){return {n:n}}});return Reflect.construct(t,[],r.proxy).n===r.proxy}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoked_new_target_forward :
    observe "function go(){const r=Proxy.revocable(function(){},{});r.revoke();return Reflect.construct(function(){},[],r.proxy)}" =
      .done (.error .typeError) := by kernel_rfl

theorem outer_construct_revoked :
    observe "function go(){const r=Proxy.revocable(class A{},{});r.revoke();const p=new Proxy(r.proxy,{construct(t,a,n){return {ok:t===r.proxy&&n===p}}});return new p().ok}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revokes_in_getter :
    observe "function go(){const r=Proxy.revocable(function(){},{get construct(){r.revoke();return (t,a,n)=>({ok:n===r.proxy})}});return new r.proxy().ok}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoke_missing_getter :
    observe "function go(){const r=Proxy.revocable(function(){},{get construct(){r.revoke();return null}});return new r.proxy()}" =
      .done (.error .typeError) := by kernel_rfl

theorem outer_target :
    observe "function go(){const base=function(){};const inner=new Proxy(base,{construct(f,a,n){return {n:n,t:f}}});const outer=new Proxy(inner,{});const o=new outer();return o.n===outer&&o.t===base}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem primitive_throw :
    observe "function go(){let n=0;const p=new Proxy(function(){n=2},{construct(){n=1;throw 'a'}});try{new p()}catch(e){return n===1&&e==='a'}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_parent :
    observe "function go(){const base=class A{constructor(x){this.x=x;this.nt=new.target}};const p=new Proxy(base,{construct(t,a,n){a[0]=a[0]+1;return Reflect.construct(t,a,n)}});class C extends p{}const o=new C(4);return o.x===5&&o.nt===C&&Object.getPrototypeOf(o)===C.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem private_brand :
    observe "function go(){class C{#x=3;read(){return this.#x}}const p=new Proxy(C,{});return new p().read()===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem private_replacement :
    observe "function go(){const p=new Proxy(function(){},{construct(){return {}}});class X extends p{#x=2;constructor(){super();this.n=this.#x}}return new X().n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_inner :
    observe "function go(){const f=function(a,b){this.t=new.target;this.sum=a+b};const g=f.bind(null,4);const p=new Proxy(g,{});const x=new p(2);return x.t===p&&x.sum===6&&Object.getPrototypeOf(x)===Object.getPrototypeOf({})}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_outer :
    observe "function go(){const f=function(a,b){this.t=new.target;this.sum=a+b};const p=new Proxy(f,{construct(t,a,n){return {t:n,v:a[0]+a[1]}}});const g=p.bind(null,4);const x=new g(5);return x.t===p&&x.v===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_same :
    observe "function go(){const fn=function(a){this.a=a};const p=new Proxy(fn,{construct(t,a,n){return new t(a[0])}});return new p(2).a===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_prototype_throw :
    observe "function go(){const v={};const p=new Proxy(function(){},{get(t,k,r){throw v}});try{new p()}catch(e){return e===v}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_order :
    observe "function go(){let log='';const p=new Proxy(function(){log=log+'b'},{get construct(){log=log+'c';return null},get(t,k,r){log=log+'p';return t[k]}});Reflect.construct(p,{get length(){log=log+'l';return 1},get 0(){log=log+'0';return 5}});return log==='l0cpb'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_constructor_method :
    observe "function go(){let n=0;const p=new Proxy({f(){}}.f,{get construct(){n=1}});try{new p()}catch{return n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ProxyConstructTests

#print axioms JsProof.Flow.ProxyConstructTests.construct_args
#print axioms JsProof.Flow.ProxyConstructTests.construct_nt
#print axioms JsProof.Flow.ProxyConstructTests.construct_trap
#print axioms JsProof.Flow.ProxyConstructTests.construct_notCtor
#print axioms JsProof.Flow.ProxyConstructTests.construct_result
#print axioms JsProof.Flow.ProxyConstructTests.construct_classCall
#print axioms JsProof.Flow.ProxyConstructTests.construct_classNew
#print axioms JsProof.Flow.ProxyConstructTests.construct_reflect
#print axioms JsProof.Flow.ProxyConstructTests.construct_revoke
#print axioms JsProof.Flow.ProxyConstructTests.construct_bind
#print axioms JsProof.Flow.ProxyConstructTests.new_after_get
#print axioms JsProof.Flow.ProxyConstructTests.trap_not_method
#print axioms JsProof.Flow.ProxyConstructTests.trap_primitive
#print axioms JsProof.Flow.ProxyConstructTests.trap_returns_function
#print axioms JsProof.Flow.ProxyConstructTests.trap_returns_proxy
#print axioms JsProof.Flow.ProxyConstructTests.no_allocation_read
#print axioms JsProof.Flow.ProxyConstructTests.proto_getter
#print axioms JsProof.Flow.ProxyConstructTests.class_prototype_frozen
#print axioms JsProof.Flow.ProxyConstructTests.fallback_proto
#print axioms JsProof.Flow.ProxyConstructTests.new_target_trap
#print axioms JsProof.Flow.ProxyConstructTests.new_target_order
#print axioms JsProof.Flow.ProxyConstructTests.checked_before_args
#print axioms JsProof.Flow.ProxyConstructTests.revoked_new_target
#print axioms JsProof.Flow.ProxyConstructTests.revoked_new_target_forward
#print axioms JsProof.Flow.ProxyConstructTests.outer_construct_revoked
#print axioms JsProof.Flow.ProxyConstructTests.revokes_in_getter
#print axioms JsProof.Flow.ProxyConstructTests.revoke_missing_getter
#print axioms JsProof.Flow.ProxyConstructTests.outer_target
#print axioms JsProof.Flow.ProxyConstructTests.primitive_throw
#print axioms JsProof.Flow.ProxyConstructTests.class_parent
#print axioms JsProof.Flow.ProxyConstructTests.private_brand
#print axioms JsProof.Flow.ProxyConstructTests.private_replacement
#print axioms JsProof.Flow.ProxyConstructTests.bound_inner
#print axioms JsProof.Flow.ProxyConstructTests.bound_outer
#print axioms JsProof.Flow.ProxyConstructTests.construct_same
#print axioms JsProof.Flow.ProxyConstructTests.construct_prototype_throw
#print axioms JsProof.Flow.ProxyConstructTests.construct_order
#print axioms JsProof.Flow.ProxyConstructTests.no_constructor_method
