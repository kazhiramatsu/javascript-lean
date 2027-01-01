import FlowSpecs
import Test262Reflexivity

/-! Prototype and extensibility invariants on live and revoked proxies. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyProtoTests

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

theorem prototype_direct :
    observe "function go(){const a={};const t={__proto__:a};const p=new Proxy(t,{});return p.__proto__===a&&Object.getPrototypeOf(p)===a&&Reflect.getPrototypeOf(p)===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem get_prototype :
    observe "function go(){const a={};const h={getPrototypeOf(t){return this===h?a:null}};const p=new Proxy({},h);return Object.getPrototypeOf(p)===a&&p.__proto__===a&&Reflect.getPrototypeOf(p)===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem null_parent :
    observe "function go(){const p=new Proxy({},{getPrototypeOf(){return null}});return p.__proto__===null&&Reflect.getPrototypeOf(p)===null}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem invalid_parent :
    observe "function go(){const p=new Proxy({},{getPrototypeOf(){return 3}});return Reflect.getPrototypeOf(p)}" =
      .done (.error .typeError) := by kernel_rfl

theorem closed_same :
    observe "function go(){const a={};const t=Object.preventExtensions({__proto__:a});const p=new Proxy(t,{getPrototypeOf(){return a}});return p.__proto__===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem closed_different :
    observe "function go(){const t=Object.preventExtensions({});const p=new Proxy(t,{getPrototypeOf(){return null}});return Object.getPrototypeOf(p)}" =
      .done (.error .typeError) := by kernel_rfl

theorem prototype_after :
    observe "function go(){const t={};const p=new Proxy(t,{getPrototypeOf(t){Object.setPrototypeOf(t,null);Object.preventExtensions(t);return null}});return Reflect.getPrototypeOf(p)===null}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem set_forward :
    observe "function go(){const t={};const a={y:2};const p=new Proxy(t,{});return Object.setPrototypeOf(p,a)===p&&p.y===2&&t.__proto__===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem set_proto_order :
    observe "function go(){const t={};const h={setPrototypeOf(t,v){return Reflect.setPrototypeOf(t,v)}};const p=new Proxy(t,h);const a={q:7};p.__proto__=a;return p.q===7&&t.__proto__===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem set_proto_virtual :
    observe "function go(){const t={};const a={};const p=new Proxy(t,{setPrototypeOf(t,v){return v===a}});return Reflect.setPrototypeOf(p,a)&&t.__proto__!==a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem set_proto_false :
    observe "function go(){const p=new Proxy({},{setPrototypeOf(){return false}});return !Reflect.setPrototypeOf(p,null)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem set_proto_throw :
    observe "function go(){const p=new Proxy({},{setPrototypeOf(){return 0}});return Object.setPrototypeOf(p,null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem set_proto_legacy :
    observe "function go(){const p=new Proxy({},{setPrototypeOf(){return 0}});return Reflect.set(p,'__proto__',null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem set_proto_nonobject :
    observe "function go(){const t={};const a=t.__proto__;return Reflect.set(t,'__proto__',2)&&t.__proto__===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem set_proto_closed :
    observe "function go(){const t=Object.preventExtensions({});const p=new Proxy(t,{setPrototypeOf(){return true}});return Reflect.setPrototypeOf(p,null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem set_proto_fixed :
    observe "function go(){const a={};const t=Object.preventExtensions({__proto__:a});const p=new Proxy(t,{setPrototypeOf(){return true}});return Reflect.setPrototypeOf(p,a)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem set_proto_invalid :
    observe "function go(){let reached=false;const p=new Proxy({},{setPrototypeOf(){reached=true}});try{Reflect.setPrototypeOf(p,3)}catch{return !reached}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem set_cycle :
    observe "function go(){const a={};const b={__proto__:a};return !Reflect.setPrototypeOf(a,b)&&a.__proto__!==b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem extensible_bool :
    observe "function go(){const t={};const p=new Proxy(t,{isExtensible(t){return 3}});return Object.isExtensible(p)&&Reflect.isExtensible(p)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem extensible_invariant :
    observe "function go(){const t={};const p=new Proxy(t,{isExtensible(){return false}});return Object.isExtensible(p)}" =
      .done (.error .typeError) := by kernel_rfl

theorem extensible_after :
    observe "function go(){const p=new Proxy({},{isExtensible(t){Object.preventExtensions(t);return 0}});return !Reflect.isExtensible(p)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prevent_no :
    observe "function go(){const p=new Proxy({},{preventExtensions(){return false}});return !Reflect.preventExtensions(p)&&Reflect.isExtensible(p)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prevent_error :
    observe "function go(){const p=new Proxy({},{preventExtensions(){return false}});Object.preventExtensions(p)}" =
      .done (.error .typeError) := by kernel_rfl

theorem prevent_lying :
    observe "function go(){const p=new Proxy({},{preventExtensions(){return true}});return Reflect.preventExtensions(p)}" =
      .done (.error .typeError) := by kernel_rfl

theorem prevent_pass :
    observe "function go(){const t={};const p=new Proxy(t,{preventExtensions(t){return Reflect.preventExtensions(t)}});return Object.preventExtensions(p)===p&&!Reflect.isExtensible(t)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prevent_forward :
    observe "function go(){const t={};const p=new Proxy(t,{});return Reflect.preventExtensions(p)&&!Reflect.isExtensible(t)&&!Reflect.set(p,'x',0)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_only :
    observe "function go(){return Reflect.isExtensible(null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem proto_revoked :
    observe "function go(){const r=Proxy.revocable({},{});r.revoke();return Reflect.getPrototypeOf(r.proxy)}" =
      .done (.error .typeError) := by kernel_rfl

theorem has_revoked :
    observe "function go(){const r=Proxy.revocable({},{});r.revoke();return 'x'in r.proxy}" =
      .done (.error .typeError) := by kernel_rfl

theorem has_nested :
    observe "function go(){let seq=0;const a=new Proxy({},{has(t,k){seq++;return true}});const p=new Proxy(a,{});return 'v'in p&&seq===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem class_lookup :
    observe "function go(){class C{get value(){return this}}const p=new Proxy(new C(),{});return p.value===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_class :
    observe "function go(){class C{}const t=new C();const p=new Proxy(t,{});return Reflect.getPrototypeOf(p)===C.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ProxyProtoTests

#print axioms JsProof.Flow.ProxyProtoTests.prototype_direct
#print axioms JsProof.Flow.ProxyProtoTests.get_prototype
#print axioms JsProof.Flow.ProxyProtoTests.null_parent
#print axioms JsProof.Flow.ProxyProtoTests.invalid_parent
#print axioms JsProof.Flow.ProxyProtoTests.closed_same
#print axioms JsProof.Flow.ProxyProtoTests.closed_different
#print axioms JsProof.Flow.ProxyProtoTests.prototype_after
#print axioms JsProof.Flow.ProxyProtoTests.set_forward
#print axioms JsProof.Flow.ProxyProtoTests.set_proto_order
#print axioms JsProof.Flow.ProxyProtoTests.set_proto_virtual
#print axioms JsProof.Flow.ProxyProtoTests.set_proto_false
#print axioms JsProof.Flow.ProxyProtoTests.set_proto_throw
#print axioms JsProof.Flow.ProxyProtoTests.set_proto_legacy
#print axioms JsProof.Flow.ProxyProtoTests.set_proto_nonobject
#print axioms JsProof.Flow.ProxyProtoTests.set_proto_closed
#print axioms JsProof.Flow.ProxyProtoTests.set_proto_fixed
#print axioms JsProof.Flow.ProxyProtoTests.set_proto_invalid
#print axioms JsProof.Flow.ProxyProtoTests.set_cycle
#print axioms JsProof.Flow.ProxyProtoTests.extensible_bool
#print axioms JsProof.Flow.ProxyProtoTests.extensible_invariant
#print axioms JsProof.Flow.ProxyProtoTests.extensible_after
#print axioms JsProof.Flow.ProxyProtoTests.prevent_no
#print axioms JsProof.Flow.ProxyProtoTests.prevent_error
#print axioms JsProof.Flow.ProxyProtoTests.prevent_lying
#print axioms JsProof.Flow.ProxyProtoTests.prevent_pass
#print axioms JsProof.Flow.ProxyProtoTests.prevent_forward
#print axioms JsProof.Flow.ProxyProtoTests.reflect_only
#print axioms JsProof.Flow.ProxyProtoTests.proto_revoked
#print axioms JsProof.Flow.ProxyProtoTests.has_revoked
#print axioms JsProof.Flow.ProxyProtoTests.has_nested
#print axioms JsProof.Flow.ProxyProtoTests.class_lookup
#print axioms JsProof.Flow.ProxyProtoTests.proto_class
