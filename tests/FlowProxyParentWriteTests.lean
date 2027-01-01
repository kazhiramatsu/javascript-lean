import FlowSpecs
import Test262Reflexivity

/-! Inherited writes, descriptor lookup, prototype replacement and reflective refusal. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyParentWriteTests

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

theorem keep_receiver :
    observe "function go(){let seen;const p=new Proxy({},{set(t,k,v,r){seen=r;return true}});const a=Object.create(p);const b=Object.create(a);return (b.x=4)===4&&seen===b&&!Object.hasOwn(b,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem absent_set :
    observe "function go(){const t={x:2};const p=new Proxy(t,{});const a=Object.create(p);a.x=3;return a.x===3&&t.x===2&&Object.hasOwn(a,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherited_setter :
    observe "function go(){const t={set x(v){this.y=v}};const p=new Proxy(t,{});const a=Object.create(p);a.x=5;return a.y===5&&t.y===undefined&&!Object.hasOwn(a,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem set_false :
    observe "function go(){const p=new Proxy({},{set(){return false}});const a=Object.create(p);a.x=1}" =
      .done (.error .typeError) := by kernel_rfl

theorem reflect_false :
    observe "function go(){const p=new Proxy({},{set(){return false}});const a=Object.create(p);return !Reflect.set(a,'x',1)&&!Object.hasOwn(a,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem setter_throw :
    observe "function go(){const p=new Proxy({},{set(){throw 6}});const a=Object.create(p);try{Reflect.set(a,'x',1)}catch(e){return e===6}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem frozen_miss :
    observe "function go(){const t={};Object.defineProperty(t,'x',{value:3});const a=Object.create(new Proxy(t,{}));return !Reflect.set(a,'x',4)&&!Object.hasOwn(a,'x')&&a.x===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem post_set_check :
    observe "function go(){const t={};const p=new Proxy(t,{set(t,k,v,r){Object.defineProperty(t,k,{value:7});return true}});const a=Object.create(p);try{a.x=6}catch{return a.x===7}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem receiver_explicit :
    observe "function go(){const p=new Proxy({},{set(t,k,v,r){r.y=v;return true}});const a=Object.create(p);const b={};return Reflect.set(a,'x',3,b)&&b.y===3&&a.y===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem setter_before_trap :
    observe "function go(){let n=0;const p=new Proxy({},{set(){throw 3}});const a={__proto__:p,set x(v){n=v}};const b=Object.create(a);b.x=2;return n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem owns_before_trap :
    observe "function go(){const p=new Proxy({},{set(){throw 3}});const a={__proto__:p,x:1};a.x++;return a.x===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem own_from_inherited :
    observe "function go(){const p=new Proxy({},{set(){throw 3}});const a={__proto__:p,x:1};const b=Object.create(a);b.x=2;return b.x===2&&a.x===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem assign :
    observe "function go(){const p=new Proxy({},{set(t,k,v,r){Object.defineProperty(r,'seen',{value:v});return true}});const a=Object.create(p);return Object.assign(a,{x:8})===a&&a.seen===8&&!Object.hasOwn(a,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem delete_no_trap :
    observe "function go(){const p=new Proxy({x:3},{deleteProperty(){throw 3}});const a=Object.create(p);return delete a.x&&a.x===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem define_no_trap :
    observe "function go(){const p=new Proxy({},{defineProperty(){throw 1}});const a=Object.create(p);Object.defineProperty(a,'x',{value:4});return a.x===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_receiver :
    observe "function go(){let n=0;const p=new Proxy({},{set(t,k,v,r){n=n+1;return Reflect.set(t,k,v,r)}});const a=[];Object.setPrototypeOf(a,p);a[3]=9;return n===1&&a.length===4&&a[3]===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem legacy_on_child :
    observe "function go(){const p=new Proxy({},{});const a=Object.create(p);const b={};a.__proto__=b;return Object.getPrototypeOf(a)===b&&Object.getPrototypeOf(p)!==b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem legacy_receiver :
    observe "function go(){const p=new Proxy({},{});const a=Object.create(p);const b={};const q=Object.create(b);return Reflect.set(a,'__proto__',p,q)&&Object.getPrototypeOf(q)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem legacy_reject :
    observe "function go(){const p=new Proxy({},{set(){return false}});const a=Object.create(p);try{a.__proto__=null}catch{return Object.getPrototypeOf(a)===p}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_cycle_boundary :
    observe "function go(){const a={x:3};const p=new Proxy(a,{});return Reflect.setPrototypeOf(a,p)&&a.x===3&&Object.getPrototypeOf(a)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem ordinary_cycle :
    observe "function go(){const a={};const p=new Proxy({},{});Object.setPrototypeOf(a,p);const b=Object.create(a);return !Reflect.setPrototypeOf(a,b)&&Object.getPrototypeOf(a)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_not_called :
    observe "function go(){let n=0;const p=new Proxy({},{getPrototypeOf(){n=1}});const q=Object.create(p);const a={};return Reflect.setPrototypeOf(a,q)&&n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proxy_parent_proto :
    observe "function go(){const a={};const p=new Proxy(a,{});const q=new Proxy({f:2},{});Object.setPrototypeOf(p,q);return Object.getPrototypeOf(a)===q&&p.f===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem newly_created_shadow :
    observe "function go(){let n=0;const p=new Proxy({},{set(t,k,v,r){n=n+1;return Reflect.set(t,k,v,r)}});const a=Object.create(p);a.x=1;a.x=2;return a.x===2&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem revoked_set :
    observe "function go(){const h=Proxy.revocable({},{});const a=Object.create(h.proxy);h.revoke();return Reflect.set(a,'x',1)}" =
      .done (.error .typeError) := by kernel_rfl

theorem revoked_shadow :
    observe "function go(){const h=Proxy.revocable({},{});const a={__proto__:h.proxy,x:1};h.revoke();a.x=2;return a.x===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem setter_updates_proto :
    observe "function go(){const q={x:5};const p=new Proxy({},{set(t,k,v,r){Object.setPrototypeOf(r,q);return true}});const a=Object.create(p);a.x=1;return a.x===5&&!Object.hasOwn(a,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem set_on_callable :
    observe "function go(){const p=new Proxy(function(){},{set(t,k,v,r){Object.defineProperty(r,k,{value:v});return true}});const a=Object.create(p);a.x=1;return a.x===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_nonextensible :
    observe "function go(){const a={};const p=new Proxy({},{});Object.preventExtensions(a);return !Reflect.setPrototypeOf(a,p)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proxy_after_descriptor :
    observe "function go(){let n=0;const p=new Proxy({value:3},{has(t,k){n=n+1;return k==='value'},get(t,k,r){return r.y}});const d={__proto__:p,y:4};const o={};Object.defineProperty(o,'x',d);return n===6&&o.x===4}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ProxyParentWriteTests

#print axioms JsProof.Flow.ProxyParentWriteTests.keep_receiver
#print axioms JsProof.Flow.ProxyParentWriteTests.absent_set
#print axioms JsProof.Flow.ProxyParentWriteTests.inherited_setter
#print axioms JsProof.Flow.ProxyParentWriteTests.set_false
#print axioms JsProof.Flow.ProxyParentWriteTests.reflect_false
#print axioms JsProof.Flow.ProxyParentWriteTests.setter_throw
#print axioms JsProof.Flow.ProxyParentWriteTests.frozen_miss
#print axioms JsProof.Flow.ProxyParentWriteTests.post_set_check
#print axioms JsProof.Flow.ProxyParentWriteTests.receiver_explicit
#print axioms JsProof.Flow.ProxyParentWriteTests.setter_before_trap
#print axioms JsProof.Flow.ProxyParentWriteTests.owns_before_trap
#print axioms JsProof.Flow.ProxyParentWriteTests.own_from_inherited
#print axioms JsProof.Flow.ProxyParentWriteTests.assign
#print axioms JsProof.Flow.ProxyParentWriteTests.delete_no_trap
#print axioms JsProof.Flow.ProxyParentWriteTests.define_no_trap
#print axioms JsProof.Flow.ProxyParentWriteTests.array_receiver
#print axioms JsProof.Flow.ProxyParentWriteTests.legacy_on_child
#print axioms JsProof.Flow.ProxyParentWriteTests.legacy_receiver
#print axioms JsProof.Flow.ProxyParentWriteTests.legacy_reject
#print axioms JsProof.Flow.ProxyParentWriteTests.proto_cycle_boundary
#print axioms JsProof.Flow.ProxyParentWriteTests.ordinary_cycle
#print axioms JsProof.Flow.ProxyParentWriteTests.proto_not_called
#print axioms JsProof.Flow.ProxyParentWriteTests.proxy_parent_proto
#print axioms JsProof.Flow.ProxyParentWriteTests.newly_created_shadow
#print axioms JsProof.Flow.ProxyParentWriteTests.revoked_set
#print axioms JsProof.Flow.ProxyParentWriteTests.revoked_shadow
#print axioms JsProof.Flow.ProxyParentWriteTests.setter_updates_proto
#print axioms JsProof.Flow.ProxyParentWriteTests.set_on_callable
#print axioms JsProof.Flow.ProxyParentWriteTests.proto_nonextensible
#print axioms JsProof.Flow.ProxyParentWriteTests.proxy_after_descriptor
