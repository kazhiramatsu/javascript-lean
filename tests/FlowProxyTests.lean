import FlowSpecs
import Test262Reflexivity

/-! Proxy lookup, receivers, revocation and the in operator. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyTests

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

theorem identity :
    observe "function go(){const t={};const p=new Proxy(t,{});return p!==t&&p!==new Proxy(t,{})&&p===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem missing_handler :
    observe "function go(){return new Proxy({})}" =
      .done (.error .typeError) := by kernel_rfl

theorem primitive_handler :
    observe "function go(){return new Proxy({},42)}" =
      .done (.error .typeError) := by kernel_rfl

theorem primitive_target :
    observe "function go(){return Proxy.revocable(null,{})}" =
      .done (.error .typeError) := by kernel_rfl

theorem not_factory :
    observe "function go(){return Proxy({},{})}" =
      .done (.error .typeError) := by kernel_rfl

theorem shadow_constructor :
    observe "function go(){const Proxy=function Box(t){this.x=t};return new Proxy(8,2).x===8}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_call :
    observe "function go(){const Proxy=t=>t;return Proxy(42)===42}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_pair :
    observe "function go(){const Proxy={revocable(t){return this}};return Proxy.revocable({})===Proxy}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_reflect :
    observe "function go(){const Reflect={get(t,k){return this}};return Reflect.get({},'x')===Reflect}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem lookup_first :
    observe "function go(){let n=0;const h={get get(){n++;return (t,k,r)=>n+t[k]}};const p=new Proxy({x:4},h);return p.x===5&&p.x===6}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem handler_identity :
    observe "function go(){const h={get(t,k,r){return this===h&&r===p&&t===a&&k==='x'}};const a={};const p=new Proxy(a,h);return p.x}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherited_trap :
    observe "function go(){const h={__proto__:{get(t,k){return this.y+t[k]}},y:3};return new Proxy({a:4},h).a===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem forward_get :
    observe "function go(){const t={get x(){return this}};const p=new Proxy(t,{});return p.x===p&&Reflect.get(p,'x',t)===t&&Reflect.get(p,'x',undefined)===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nonobject_receiver :
    observe "function go(){const t={get x(){return this}};return Reflect.get(new Proxy(t,{}),'x',3)===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem transparent_null :
    observe "function go(){const p=new Proxy({answer:9},{get:null});return p.answer===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bad_trap :
    observe "function go(){return new Proxy({},{get:0}).a}" =
      .done (.error .typeError) := by kernel_rfl

theorem abrupt_lookup :
    observe "function go(){let n=0;const p=new Proxy({get x(){n++}},{get get(){throw 2}});try{p.x}catch(e){return n===0&&e===2}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem abrupt_call :
    observe "function go(){const t={x:0};const p=new Proxy(t,{get(t){t.x=7;throw t}});try{p.x}catch(e){return e===t&&e.x===7}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem frozen_match :
    observe "function go(){const t=Object.defineProperty({},'x',{value:3});return new Proxy(t,{get(){return 3}}).x===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem frozen_change :
    observe "function go(){const t=Object.defineProperty({},'x',{value:3});return new Proxy(t,{get(){return 4}}).x}" =
      .done (.error .typeError) := by kernel_rfl

theorem frozen_zero :
    observe "function go(){const t=Object.defineProperty({},'x',{value:0});return new Proxy(t,{get(){return -0}}).x}" =
      .done (.error .typeError) := by kernel_rfl

theorem frozen_nan :
    observe "function go(){const t=Object.defineProperty({},'x',{value:0/0});return Object.is(new Proxy(t,{get(){return 0/0}}).x,0/0)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem frozen_accessor :
    observe "function go(){const t=Object.defineProperty({},'x',{get:undefined});return new Proxy(t,{get(){return null}}).x}" =
      .done (.error .typeError) := by kernel_rfl

theorem post_freeze :
    observe "function go(){const t={};const p=new Proxy(t,{get(t,k){Object.defineProperty(t,k,{value:2});return 3}});try{p.x}catch{return t.x===2}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem replace_target :
    observe "function go(){const t={x:1};const p=new Proxy(t,{get(t,k){delete t.x;return 2}});return p.x===2&&!('x' in t)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem chain :
    observe "function go(){const h={get(t,k,r){return r}};const p=new Proxy(new Proxy({},h),{});return p.x===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proxy_handler :
    observe "function go(){const h=new Proxy({get(t,k){return t[k]}},{get(t,k){return t[k]}});return new Proxy({x:22},h).x===22}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revocation :
    observe "function go(){const r=Proxy.revocable({x:1},{});const ok=r.proxy.x===1;const stop=r.revoke;stop();stop();try{r.proxy.x}catch{return ok}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoke_getter :
    observe "function go(){let r;r=Proxy.revocable({x:7},{get get(){r.revoke();return (t,k)=>t[k]}});const v=r.proxy.x;try{r.proxy.x}catch{return v===7}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoke_forward :
    observe "function go(){let r;r=Proxy.revocable({x:5},{get get(){r.revoke()}});return r.proxy.x===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoked_as_target :
    observe "function go(){const r=Proxy.revocable({},{});r.revoke();const p=new Proxy(r.proxy,{});return p.x}" =
      .done (.error .typeError) := by kernel_rfl

theorem revoked_as_handler :
    observe "function go(){const r=Proxy.revocable({},{});r.revoke();const p=new Proxy({},r.proxy);return p.x}" =
      .done (.error .typeError) := by kernel_rfl

theorem private_owner :
    observe "function go(){class C{#x=2;owns(t){return #x in t}}const c=new C();const p=new Proxy(c,{});return c.owns(c)&&!c.owns(p)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem private_brand :
    observe "function go(){class C{#x=1;read(){return this.#x}}return new Proxy(new C(),{}).read()}" =
      .done (.error .typeError) := by kernel_rfl

theorem private_return :
    observe "function go(){class Base{constructor(x){return x}}class C extends Base{#x=4;static read(x){return x.#x}}const r=Proxy.revocable({},{});new C(r.proxy);r.revoke();return C.read(r.proxy)===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_brand :
    observe "function go(){const a=new Proxy(new Proxy([],{}),{get(){throw 0}});return Array.isArray(a)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_revoked :
    observe "function go(){const r=Proxy.revocable([],{});const p=new Proxy(r.proxy,{});r.revoke();return Array.isArray(p)}" =
      .done (.error .typeError) := by kernel_rfl

theorem get_target_guard :
    observe "function go(){return Reflect.get(0,{})}" =
      .done (.error .typeError) := by kernel_rfl

theorem ordinary_in :
    observe "function go(){const t={__proto__:{q:5},2:9};return 1+1 in t===true&&'q' in t&&'toString' in t&&!('x'in t)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem presence_getter :
    observe "function go(){const t={get x(){throw 0}};return 'x'in t&&Reflect.has(t,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem in_timing :
    observe "function go(){let n=0;try{(n=1) in (n=2)}catch{return n===2}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem loop_guard :
    observe "function go(){const t={a:1};for(let i=('a'in t);i;i=false){return true}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem syntax_in :
    observe "function go(){const t={};for(let i='a' in t;i;i=false){}return true}" =
      .parsedError := by kernel_rfl

theorem conditional_in :
    observe "function go(){const t={x:2};for(let b=true?'x'in t:false;b;b=false){return true}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem has_hook :
    observe "function go(){const t={};const h={has(t,k){return this===h&&k==='x'}};const p=new Proxy(t,h);return 'x'in p&&!('y'in p)&&Reflect.has(p,'x')&&!Object.hasOwn(p,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem has_fixed :
    observe "function go(){const t=Object.defineProperty({},'x',{value:3});return 'x'in new Proxy(t,{has(){return false}})}" =
      .done (.error .typeError) := by kernel_rfl

theorem has_closed :
    observe "function go(){const t=Object.preventExtensions({x:2});return Reflect.has(new Proxy(t,{has(){return 0}}),'x')}" =
      .done (.error .typeError) := by kernel_rfl

theorem has_removed :
    observe "function go(){const t=Object.preventExtensions({x:2});const p=new Proxy(t,{has(t,k){delete t[k];return false}});return !('x'in p)&&!('x'in t)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoked_typeof :
    observe "function go(){const r=Proxy.revocable({},{});r.revoke();return typeof r.proxy==='object'}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ProxyTests

#print axioms JsProof.Flow.ProxyTests.identity
#print axioms JsProof.Flow.ProxyTests.missing_handler
#print axioms JsProof.Flow.ProxyTests.primitive_handler
#print axioms JsProof.Flow.ProxyTests.primitive_target
#print axioms JsProof.Flow.ProxyTests.not_factory
#print axioms JsProof.Flow.ProxyTests.shadow_constructor
#print axioms JsProof.Flow.ProxyTests.shadow_call
#print axioms JsProof.Flow.ProxyTests.shadow_pair
#print axioms JsProof.Flow.ProxyTests.shadow_reflect
#print axioms JsProof.Flow.ProxyTests.lookup_first
#print axioms JsProof.Flow.ProxyTests.handler_identity
#print axioms JsProof.Flow.ProxyTests.inherited_trap
#print axioms JsProof.Flow.ProxyTests.forward_get
#print axioms JsProof.Flow.ProxyTests.nonobject_receiver
#print axioms JsProof.Flow.ProxyTests.transparent_null
#print axioms JsProof.Flow.ProxyTests.bad_trap
#print axioms JsProof.Flow.ProxyTests.abrupt_lookup
#print axioms JsProof.Flow.ProxyTests.abrupt_call
#print axioms JsProof.Flow.ProxyTests.frozen_match
#print axioms JsProof.Flow.ProxyTests.frozen_change
#print axioms JsProof.Flow.ProxyTests.frozen_zero
#print axioms JsProof.Flow.ProxyTests.frozen_nan
#print axioms JsProof.Flow.ProxyTests.frozen_accessor
#print axioms JsProof.Flow.ProxyTests.post_freeze
#print axioms JsProof.Flow.ProxyTests.replace_target
#print axioms JsProof.Flow.ProxyTests.chain
#print axioms JsProof.Flow.ProxyTests.proxy_handler
#print axioms JsProof.Flow.ProxyTests.revocation
#print axioms JsProof.Flow.ProxyTests.revoke_getter
#print axioms JsProof.Flow.ProxyTests.revoke_forward
#print axioms JsProof.Flow.ProxyTests.revoked_as_target
#print axioms JsProof.Flow.ProxyTests.revoked_as_handler
#print axioms JsProof.Flow.ProxyTests.private_owner
#print axioms JsProof.Flow.ProxyTests.private_brand
#print axioms JsProof.Flow.ProxyTests.private_return
#print axioms JsProof.Flow.ProxyTests.array_brand
#print axioms JsProof.Flow.ProxyTests.array_revoked
#print axioms JsProof.Flow.ProxyTests.get_target_guard
#print axioms JsProof.Flow.ProxyTests.ordinary_in
#print axioms JsProof.Flow.ProxyTests.presence_getter
#print axioms JsProof.Flow.ProxyTests.in_timing
#print axioms JsProof.Flow.ProxyTests.loop_guard
#print axioms JsProof.Flow.ProxyTests.syntax_in
#print axioms JsProof.Flow.ProxyTests.conditional_in
#print axioms JsProof.Flow.ProxyTests.has_hook
#print axioms JsProof.Flow.ProxyTests.has_fixed
#print axioms JsProof.Flow.ProxyTests.has_closed
#print axioms JsProof.Flow.ProxyTests.has_removed
#print axioms JsProof.Flow.ProxyTests.revoked_typeof
