import FlowSpecs
import Test262Reflexivity

/-! Callable targets, handler selection, argument arrays and revocation. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyCallTests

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

theorem call_identity :
    observe "function go(){const f=function(a){return a};const p=new Proxy(f,{});return p!==f&&typeof p==='function'&&p(7)===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem call_self :
    observe "function go(){const o={q:2,m:new Proxy(function(a){return this.q+a},{})};return o.m(1)===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem call_arrow :
    observe "function go(){const f=x=>x;const p=new Proxy(f,{apply(t,r,a){return t===f&&r===undefined&&a.length===2&&a[0]===4&&a[1]===9}});return p(4,9)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem call_call :
    observe "function go(){const p=new Proxy(function(){return this},{apply(t,r,a){return t.call(r)}});const x={};return p.call(x)===x}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem call_apply :
    observe "function go(){const p=new Proxy((n)=>n,{apply(t,r,a){a[2]=21;return a.length===3&&a[2]===21}});return p.apply(null,[7])}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem call_reflect :
    observe "function go(){const p=new Proxy(function(x,y){return this.n+x+y},{});return Reflect.apply(p,{n:4},[1,2])===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem call_effect :
    observe "function go(){let x=0;const p=new Proxy(function(){x=99},{get apply(){x=x+1;return (t,r,a)=>x===2&&a[0]===1}});return p(x=1)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem call_revoked :
    observe "function go(){const r=Proxy.revocable(function(){},{});r.revoke();try{r.proxy()}catch{return typeof r.proxy==='function'}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem call_nested :
    observe "function go(){const p=new Proxy(function(a){return a},{apply(t,r,a){return a[0]}});const g=new Proxy(p,{});return g(1)===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem call_module :
    observe "function go(){const p=new Proxy(f,{get(t,k,r){return Reflect.get(t,k,r)}});return p.name==='f'&&p.call(null,3)===3} function f(x){return x}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem receiver_mutation :
    observe "function go(){const o={};const p=new Proxy(function(){},{apply(t,r,a){r.value=a[0];return r}});o.f=p;return o.f(3)===o&&o.value===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem undefined_receiver :
    observe "function go(){const f=new Proxy(()=>false,{apply(t,r){return r===undefined}});return f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem lexical_this :
    observe "function go(){const o={f(){return new Proxy(()=>this,{})}};const p=o.f();return p.call(null)===o}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_once :
    observe "function go(){let n=0;const h={get apply(){n=n+1;return function(t,r,a){return n===1&&this===h&&a.length===0}}};const p=new Proxy(()=>false,h);return p()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_getter :
    observe "function go(){let n=0;const p=new Proxy((x)=>x,{get get(){n=1;return null}});return p(true)&&n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_abrupt :
    observe "function go(){const x={};const p=new Proxy(()=>false,{get apply(){throw x}});try{p()}catch(e){return e===x}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem body_abrupt :
    observe "function go(){const x={};let y=0;const p=new Proxy(()=>false,{apply(){y=1;throw x}});try{p()}catch(e){return e===x&&y===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem null_trap :
    observe "function go(){const p=new Proxy((x)=>x,{apply:null});return p(true)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem invalid_trap :
    observe "function go(){new Proxy(()=>true,{apply:3})()}" =
      .done (.error .typeError) := by kernel_rfl

theorem not_function :
    observe "function go(){let n=0;const p=new Proxy({},{get apply(){n=1;return null}});try{p(n=2)}catch{return n===2&&typeof p==='object'}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_apply :
    observe "function go(){const p=new Proxy((()=>0).call,{});const f=x=>x;return Reflect.apply(p,f,[null,1])===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_trap :
    observe "function go(){const h={apply:new Proxy(()=>true,{})};const p=new Proxy(()=>0,h);return p()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bad_list :
    observe "function go(){const h={apply(){return true}};const p=new Proxy(()=>false,h);return Reflect.apply(p,null,1)}" =
      .done (.error .typeError) := by kernel_rfl

theorem trapped_class :
    observe "function go(){class A{}const p=new Proxy(A,{apply(t,r,a){return t===A&&a.length===0}});return p()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_type_error :
    observe "function go(){class C{}const p=new Proxy(C,{});return p()}" =
      .done (.error .typeError) := by kernel_rfl

theorem array_shape :
    observe "function go(){const p=new Proxy(()=>false,{apply(t,r,a){const d=Reflect.getOwnPropertyDescriptor(a,'length');const e=Object.getOwnPropertyDescriptor(a,'0');return a.length===1&&d.writable&&!d.configurable&&!d.enumerable&&e.writable&&e.enumerable&&e.configurable&&e.value===5}});return p(5)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_prototype :
    observe "function go(){const p=new Proxy(()=>false,{apply(t,r,a){return Object.getPrototypeOf(a)===Object.getPrototypeOf([])}});return p()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_length :
    observe "function go(){const p=new Proxy(()=>false,{apply(t,r,a){a.length=1;return a[0]===1&&!('1' in a)}});return p(1,2)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_brand :
    observe "function go(){const p=new Proxy(()=>false,{apply(t,r,a){return Array.isArray(a)&&!Array.isArray(t)}});return p()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_identity :
    observe "function go(){let prev;const p=new Proxy(()=>false,{apply(t,r,a){if(prev)return prev!==a;prev=a;return false}});return !p(7)&&p(7)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_apply :
    observe "function go(){const p=new Proxy((a,b,c)=>a+b+c,{apply(t,r,a){a[1]=5;return Reflect.apply(t,r,a)}});return p(1,2,3)===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revocation_keeps_trap :
    observe "function go(){const p=Proxy.revocable(()=>false,{get apply(){p.revoke();return ()=>true}});const fn=p.proxy;return fn()&&typeof fn==='function'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revocation_keeps_base :
    observe "function go(){const p=Proxy.revocable(x=>x,{get apply(){p.revoke();return null}});const fn=p.proxy;return fn(true)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoked_after_arguments :
    observe "function go(){const r=Proxy.revocable(()=>true,{});const p=r.proxy;r.revoke();let n=0;try{Reflect.apply(p,null,{get length(){n=1;return 0}})}catch{return n===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem outer_wraps_revoked :
    observe "function go(){const r=Proxy.revocable(()=>1,{});r.revoke();const p=new Proxy(r.proxy,{apply(){return true}});return typeof p==='function'&&p()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inner_revoked :
    observe "function go(){const r=Proxy.revocable(()=>1,{});const p=new Proxy(r.proxy,{});r.revoke();return p()}" =
      .done (.error .typeError) := by kernel_rfl

theorem trap_calls_target :
    observe "function go(){let y=0;const p=new Proxy(function(){y=this.x},{apply(t,r,a){return t.apply(r,a)}});return Reflect.apply(p,{x:5},[])===undefined&&y===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_order :
    observe "function go(){let log='';const p=new Proxy(x=>x,{get apply(){log=log+'g';return (t,r,a)=>{log=log+'a';return t(a[0])}}});const list={get length(){log=log+'l';return 1},get 0(){log=log+'e';return 3}};return Reflect.apply(p,null,list)===3&&log==='lega'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem get_trap_then_call :
    observe "function go(){const f=function(x){return x};const p=new Proxy(f,{get(t,k,r){return Reflect.get(t,k,r)},apply(t,r,a){return a[0]}});return p.call({},7)===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem apply_bound_target :
    observe "function go(){const f=function(a,b){return this.x+a+b};const p=new Proxy(f.bind({x:2},3),{});return p(4)===9}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ProxyCallTests

#print axioms JsProof.Flow.ProxyCallTests.call_identity
#print axioms JsProof.Flow.ProxyCallTests.call_self
#print axioms JsProof.Flow.ProxyCallTests.call_arrow
#print axioms JsProof.Flow.ProxyCallTests.call_call
#print axioms JsProof.Flow.ProxyCallTests.call_apply
#print axioms JsProof.Flow.ProxyCallTests.call_reflect
#print axioms JsProof.Flow.ProxyCallTests.call_effect
#print axioms JsProof.Flow.ProxyCallTests.call_revoked
#print axioms JsProof.Flow.ProxyCallTests.call_nested
#print axioms JsProof.Flow.ProxyCallTests.call_module
#print axioms JsProof.Flow.ProxyCallTests.receiver_mutation
#print axioms JsProof.Flow.ProxyCallTests.undefined_receiver
#print axioms JsProof.Flow.ProxyCallTests.lexical_this
#print axioms JsProof.Flow.ProxyCallTests.getter_once
#print axioms JsProof.Flow.ProxyCallTests.no_getter
#print axioms JsProof.Flow.ProxyCallTests.getter_abrupt
#print axioms JsProof.Flow.ProxyCallTests.body_abrupt
#print axioms JsProof.Flow.ProxyCallTests.null_trap
#print axioms JsProof.Flow.ProxyCallTests.invalid_trap
#print axioms JsProof.Flow.ProxyCallTests.not_function
#print axioms JsProof.Flow.ProxyCallTests.native_apply
#print axioms JsProof.Flow.ProxyCallTests.native_trap
#print axioms JsProof.Flow.ProxyCallTests.bad_list
#print axioms JsProof.Flow.ProxyCallTests.trapped_class
#print axioms JsProof.Flow.ProxyCallTests.class_type_error
#print axioms JsProof.Flow.ProxyCallTests.array_shape
#print axioms JsProof.Flow.ProxyCallTests.array_prototype
#print axioms JsProof.Flow.ProxyCallTests.array_length
#print axioms JsProof.Flow.ProxyCallTests.array_brand
#print axioms JsProof.Flow.ProxyCallTests.array_identity
#print axioms JsProof.Flow.ProxyCallTests.array_apply
#print axioms JsProof.Flow.ProxyCallTests.revocation_keeps_trap
#print axioms JsProof.Flow.ProxyCallTests.revocation_keeps_base
#print axioms JsProof.Flow.ProxyCallTests.revoked_after_arguments
#print axioms JsProof.Flow.ProxyCallTests.outer_wraps_revoked
#print axioms JsProof.Flow.ProxyCallTests.inner_revoked
#print axioms JsProof.Flow.ProxyCallTests.trap_calls_target
#print axioms JsProof.Flow.ProxyCallTests.method_order
#print axioms JsProof.Flow.ProxyCallTests.get_trap_then_call
#print axioms JsProof.Flow.ProxyCallTests.apply_bound_target
