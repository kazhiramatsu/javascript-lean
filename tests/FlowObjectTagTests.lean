import FlowSpecs
import Test262Reflexivity

/-! Object prototype tags, brand sampling and the immutable intrinsic references. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ObjectTagTests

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

theorem tagcoerce_tags :
    observe "function go(){let log='';const a={get [Symbol.toStringTag](){log+='a';return 'Nice'}};return Object.prototype.toString.call(a)==='[object Nice]'&&log==='a'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_arraybrand :
    observe "function go(){return Object.prototype.toString.call(new Proxy([],{}))==='[object Array]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_nullish :
    observe "function go(){const f=Object.prototype.toString;return f.call(null)==='[object Null]'&&f()==='[object Undefined]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_primitives :
    observe "function go(){const f=Object.prototype.toString;return f.call(1)==='[object Number]'&&f.call(1n)==='[object BigInt]'&&f.call('')==='[object String]'&&f.call(false)==='[object Boolean]'&&f.call(Symbol.toPrimitive)==='[object Symbol]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_native :
    observe "function go(){const f=Object.prototype.toString;return f.call(go)==='[object Function]'&&f.call(new TypeError())==='[object Error]'&&f.call(Array.prototype)==='[object Array]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_error_proxy :
    observe "function go(){const error=new TypeError();const p=new Proxy(error,{});return Object.prototype.toString.call(p)==='[object Object]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_callable_proxy :
    observe "function go(){const f=Object.prototype.toString;return f.call(new Proxy(()=>0,{}))==='[object Function]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_callable_override :
    observe "function go(){const f=()=>0;f[Symbol.toStringTag]='Callback';return Object.prototype.toString.call(f)==='[object Callback]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_native_override :
    observe "function go(){const e=Error();e[Symbol.toStringTag]='Internal';return Object.prototype.toString.call(e)==='[object Internal]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_only_text :
    observe "function go(){const x={ [Symbol.toStringTag]:{toString(){throw 2}}};return x.toString()==='[object Object]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_empty_tag :
    observe "function go(){return ({[Symbol.toStringTag]:''}).toString()==='[object ]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_tag_on_parent :
    observe "function go(){const p={get [Symbol.toStringTag](){return this.label}};const a={__proto__:p,label:'P'};return a.toString()==='[object P]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_tag_object_removed :
    observe "function go(){const a={};a[Symbol.toStringTag]='T';const x=a.toString();delete a[Symbol.toStringTag];return x==='[object T]'&&a.toString()==='[object Object]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_tag_throws :
    observe "function go(){const a={get [Symbol.toStringTag](){throw 42}};try{a.toString()}catch(e){return e===42}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_tag_lone_surrogate :
    observe "function go(){const a={[Symbol.toStringTag]:'\\ud800'};return a.toString()==='[object \\ud800]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_tag_order :
    observe "function go(){let text='';const a={get [Symbol.toStringTag](){text+='tag';return 'A'},valueOf(){text+='value';return {}}};return a+5==='[object A]5'&&text==='valuetag'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_revoked :
    observe "function go(){const p=Proxy.revocable([],{});p.revoke();return Object.prototype.toString.call(p.proxy)}" =
      .done (.error .typeError) := by kernel_rfl

theorem tagcoerce_sample_before_trap :
    observe "function go(){let n=0;const a=Proxy.revocable([],{get(t,k,r){a.revoke();n++;return null}});return Object.prototype.toString.call(a.proxy)==='[object Array]'&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_change_before_second :
    observe "function go(){const x=Proxy.revocable({},{});const a={valueOf(){x.revoke();return {}},toString(){return Object.prototype.toString.call(x.proxy)}};return a+1}" =
      .done (.error .typeError) := by kernel_rfl

theorem tagcoerce_value_identity :
    observe "function go(){const a=Proxy.revocable({},{});const p=a.proxy;a.revoke();return Object.prototype.valueOf.call(p)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_value_null :
    observe "function go(){return Object.prototype.valueOf.call(null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem tagcoerce_value_unbound :
    observe "function go(){const f=Object.prototype.valueOf;return f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem tagcoerce_root_methods :
    observe "function go(){const o={};return o.toString===Object.prototype.toString&&o.valueOf===Object['prototype'].valueOf&&o.valueOf()===o}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_root_names :
    observe "function go(){const o={};return o.valueOf.name==='valueOf'&&o.valueOf.length===0&&o.toString.name==='toString'&&o.toString.length===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_descriptor :
    observe "function go(){const d=Object.getOwnPropertyDescriptor(Object.prototype,'valueOf');return d.value===({}).valueOf&&d.configurable&&!d.enumerable&&d.writable}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_own_receiver :
    observe "function go(){const f=Reflect.get(Object.prototype,'toString',null);return f===({}).toString}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_object_shadow :
    observe "function go(){const Object={prototype:{toString(){return 'shadow'}}};return Object.prototype.toString()==='shadow'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_array_shadow :
    observe "function go(){const Array={prototype:{x:123}};return Array['prototype'].x===123}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_shadow_tdz :
    observe "function go(){return Object.prototype;const Object={}}" =
      .done (.error .referenceError) := by kernel_rfl

theorem tagcoerce_array_direct :
    observe "function go(){return Object.getPrototypeOf([])===Array.prototype&&Array.isArray(Array.prototype)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_change_tag_prototype :
    observe "function go(){const e=Error('bad');Object.setPrototypeOf(e,null);return Object.prototype.toString.call(e)==='[object Error]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tagcoerce_blocked_array :
    observe "function go(){return [1]+2}" =
      .blocked "array string conversion" := by kernel_rfl

theorem tagcoerce_blocked_value_boxing :
    observe "function go(){return Object.prototype.valueOf.call(1)}" =
      .blocked "object valueOf wrapper" := by kernel_rfl

theorem tagcoerce_blocked_object_change :
    observe "function go(){Object.prototype.valueOf=()=>1;return true}" =
      .blocked "intrinsic property" := by kernel_rfl

theorem tagcoerce_blocked_function :
    observe "function go(){return go+''}" =
      .blocked "function property" := by kernel_rfl

theorem tagcoerce_blocked_to_locale :
    observe "function go(){return ({}).toLocaleString()}" =
      .blocked "intrinsic property" := by kernel_rfl

end JsProof.Flow.ObjectTagTests

#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_tags
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_arraybrand
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_nullish
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_primitives
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_native
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_error_proxy
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_callable_proxy
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_callable_override
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_native_override
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_only_text
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_empty_tag
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_tag_on_parent
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_tag_object_removed
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_tag_throws
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_tag_lone_surrogate
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_tag_order
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_revoked
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_sample_before_trap
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_change_before_second
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_value_identity
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_value_null
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_value_unbound
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_root_methods
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_root_names
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_descriptor
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_own_receiver
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_object_shadow
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_array_shadow
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_shadow_tdz
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_array_direct
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_change_tag_prototype
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_blocked_array
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_blocked_value_boxing
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_blocked_object_change
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_blocked_function
#print axioms JsProof.Flow.ObjectTagTests.tagcoerce_blocked_to_locale
