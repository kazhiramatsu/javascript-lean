import FlowSpecs
import Test262Reflexivity

/-! First proxy reached by Get and HasProperty. An earlier own hit shadows even a revoked proxy. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyParentTests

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

theorem inherited_trap :
    observe "function go(){const p=new Proxy({},{get(t,k,r){return r}});const a=Object.create(p);return a.x===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem direct_chain :
    observe "function go(){const p=new Proxy({x:4},{});const a=Object.create(p);const b=Object.create(a);return b.x===4&&Object.getPrototypeOf(a)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem literal_prototype :
    observe "function go(){const p=new Proxy({x:4},{});const a={__proto__:p};return a.x===4&&Object.getPrototypeOf(a)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem change :
    observe "function go(){const t={x:3};const p=new Proxy(t,{});const a={};Object.setPrototypeOf(a,p);return a.x===3&&Object.getPrototypeOf(a)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem legacy_change :
    observe "function go(){const p=new Proxy({x:3},{});const a={};a.__proto__=p;return a.x===3&&a.__proto__===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_change :
    observe "function go(){const p=new Proxy({x:2},{});const a={};return Reflect.setPrototypeOf(a,p)&&a.x===2&&Reflect.getPrototypeOf(a)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem absent_get :
    observe "function go(){let n=0;const p=new Proxy({get x(){n=n+1;return this.y}},{});const a={__proto__:p,y:4};return a.x===4&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadowed_get :
    observe "function go(){let n=0;const p=new Proxy({},{get(){n=n+1;return 0}});const a={__proto__:p,k:3};const b=Object.create(a);return b.k===3&&n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem absent_behind_trap :
    observe "function go(){let n=0;const p=new Proxy({},{get(t,k,r){n=n+1;return undefined}});const a={__proto__:p};return a.k===undefined&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem receiver_change :
    observe "function go(){const p=new Proxy({},{get(t,k,r){return r}});const a=Object.create(p);const r={};return Reflect.get(a,'key',r)===r&&Reflect.get(a,'key',null)===null}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherited_method :
    observe "function go(){const p=new Proxy({method(){return this.value}},{});const a={__proto__:p,value:5};return a.method()===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prototype_not_read :
    observe "function go(){let n=0;const p=new Proxy({value:8},{getPrototypeOf(){n=n+1;return null}});const a={__proto__:p};return a.value===8&&n===0&&Object.getPrototypeOf(a)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem chain_revoke :
    observe "function go(){const h=Proxy.revocable({x:4},{});const a={__proto__:h.proxy,y:2};h.revoke();try{a.x}catch{return a.y===2&&Object.getPrototypeOf(a)===h.proxy}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoked_create :
    observe "function go(){const h=Proxy.revocable({},{});h.revoke();const a=Object.create(h.proxy);return Object.getPrototypeOf(a)===h.proxy}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoked_below_hit :
    observe "function go(){const h=Proxy.revocable({},{});const a={__proto__:h.proxy,y:2};const b=Object.create(a);h.revoke();return b.y===2&&'y' in b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem has_trap :
    observe "function go(){let n=0;const p=new Proxy({x:4},{has(t,k){n=n+1;return k==='y'}});const a=Object.create(p);return !('x' in a)&&'y' in a&&n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem own_before_has :
    observe "function go(){let n=0;const p=new Proxy({},{has(){n=n+1;return false}});const a={__proto__:p,k:3};return 'k' in a&&Object.hasOwn(a,'k')&&n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem has_no_get :
    observe "function go(){const p=new Proxy({a:3},{get(){throw 3}});const a=Object.create(p);return Reflect.has(a,'a')&&!Reflect.has(a,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem trap_throws :
    observe "function go(){const e={};const p=new Proxy({},{get(){throw e}});const a=Object.create(p);try{a.y}catch(x){return x===e}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem throw_while_testing :
    observe "function go(){const p=new Proxy({},{has(){throw 3}});const a=Object.create(p);try{return 'x' in a}catch(e){return e===3}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem assigned_no_own :
    observe "function go(){const p=new Proxy({x:2},{});const a=Object.create(p);const b=Object.assign({},a);return !('x' in b)&&a.x===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nested_proxies :
    observe "function go(){let s='';const p=new Proxy({x:1},{get(t,k,r){s=s+'i';return Reflect.get(t,k,r)}});const q=new Proxy(Object.create(p),{get(t,k,r){s=s+'o';return Reflect.get(t,k,r)}});const b=Object.create(q);return b.x===1&&s==='oi'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem stop_before_deeper :
    observe "function go(){const p=new Proxy({},{get(){throw 1}});const q=new Proxy(Object.create(p),{get(){return 2}});const a=Object.create(q);return a.x===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem skipping_two_nodes :
    observe "function go(){const p=new Proxy({},{get(t,k,r){return r}});const b=Object.create(Object.create(p));return b.x===b&&!Object.hasOwn(b,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem target_behind_prototype :
    observe "function go(){const p=new Proxy({x:7},{});const a=Object.create(p);const b=new Proxy(a,{});return b.x===7&&'x' in b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem replacing_during_get :
    observe "function go(){const q={x:5};const p=new Proxy({},{get(t,k,r){Object.setPrototypeOf(r,q);return 2}});const a=Object.create(p);return a.x===2&&a.x===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem chained_has :
    observe "function go(){let order='';const p=new Proxy({x:1},{has(t,k){order=order+'i';return true}});const q=new Proxy(Object.create(p),{has(t,k){order=order+'o';return Reflect.has(t,k)}});return 'x' in Object.create(q)&&order==='oi'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_revoke_on_parent_query :
    observe "function go(){const p=Proxy.revocable({},{getPrototypeOf(){throw 7}});const a=Object.create(p.proxy);p.revoke();return Object.getPrototypeOf(a)===p.proxy}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherited_callable :
    observe "function go(){const p=new Proxy(function(){},{get(t,k,r){return r}});const a=Object.create(p);return typeof a==='object'&&a.x===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem missing_legacy :
    observe "function go(){const p=new Proxy(Object.create(null),{});const a=Object.create(p);return a.__proto__===undefined&&Object.getPrototypeOf(a)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ProxyParentTests

#print axioms JsProof.Flow.ProxyParentTests.inherited_trap
#print axioms JsProof.Flow.ProxyParentTests.direct_chain
#print axioms JsProof.Flow.ProxyParentTests.literal_prototype
#print axioms JsProof.Flow.ProxyParentTests.change
#print axioms JsProof.Flow.ProxyParentTests.legacy_change
#print axioms JsProof.Flow.ProxyParentTests.reflect_change
#print axioms JsProof.Flow.ProxyParentTests.absent_get
#print axioms JsProof.Flow.ProxyParentTests.shadowed_get
#print axioms JsProof.Flow.ProxyParentTests.absent_behind_trap
#print axioms JsProof.Flow.ProxyParentTests.receiver_change
#print axioms JsProof.Flow.ProxyParentTests.inherited_method
#print axioms JsProof.Flow.ProxyParentTests.prototype_not_read
#print axioms JsProof.Flow.ProxyParentTests.chain_revoke
#print axioms JsProof.Flow.ProxyParentTests.revoked_create
#print axioms JsProof.Flow.ProxyParentTests.revoked_below_hit
#print axioms JsProof.Flow.ProxyParentTests.has_trap
#print axioms JsProof.Flow.ProxyParentTests.own_before_has
#print axioms JsProof.Flow.ProxyParentTests.has_no_get
#print axioms JsProof.Flow.ProxyParentTests.trap_throws
#print axioms JsProof.Flow.ProxyParentTests.throw_while_testing
#print axioms JsProof.Flow.ProxyParentTests.assigned_no_own
#print axioms JsProof.Flow.ProxyParentTests.nested_proxies
#print axioms JsProof.Flow.ProxyParentTests.stop_before_deeper
#print axioms JsProof.Flow.ProxyParentTests.skipping_two_nodes
#print axioms JsProof.Flow.ProxyParentTests.target_behind_prototype
#print axioms JsProof.Flow.ProxyParentTests.replacing_during_get
#print axioms JsProof.Flow.ProxyParentTests.chained_has
#print axioms JsProof.Flow.ProxyParentTests.no_revoke_on_parent_query
#print axioms JsProof.Flow.ProxyParentTests.inherited_callable
#print axioms JsProof.Flow.ProxyParentTests.missing_legacy
