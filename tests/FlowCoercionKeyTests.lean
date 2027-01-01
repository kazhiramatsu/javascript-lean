import FlowSpecs
import Test262Reflexivity

/-! Key retention, late assignment conversion and symbol-preserving references. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.CoercionKeyTests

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

theorem keyscoerce_assignment_rhs :
    observe "function go(){let s='';const k={toString(){s+='key';return 'x'}};const a={};a[k]=(s+='rhs');return s==='rhskey'&&a.x==='rhs'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_read_then_args :
    observe "function go(){let s='';const k={toString(){s+='key';return 'f'}};const a={f(x){return this===a&&x==='keyarg'}};return a[k](s+='arg')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_throwing_rhs :
    observe "function go(){let n=0;const k={toString(){n++;return 'x'}};const t={};const f=()=>{throw 4};try{t[k]=f()}catch(e){return e===4&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_null_read :
    observe "function go(){let n=0;const k={toString(){n++}};try{null[k]}catch(e){return e instanceof TypeError&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_null_write :
    observe "function go(){let n=0;const k={toString(){n++}};try{null[k]=(n=4)}catch(e){return e instanceof TypeError&&n===4}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_null_compound :
    observe "function go(){let n=0;const k={toString(){n++}};try{null[k]+=(n=4)}catch(e){return e instanceof TypeError&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_logical_skip :
    observe "function go(){let i=0;const t={x:false};const k={toString(){i++;return 'x'}};t[k]&&=(i+=10);return i===1&&t.x===false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_second_key :
    observe "function go(){let i=0;const t={a:1,b:2};const k={toString(){return i++===0?'a':'b'}};t[k]+=4;return t.a*10+t.b}" =
      .done (.ok (num 52)) := by kernel_rfl

theorem keyscoerce_update_count :
    observe "function go(){let i=0;const t={x:3};const k={toString(){i++;return 'x'}};t[k]++;return i}" =
      .done (.ok (num 1)) := by kernel_rfl

theorem keyscoerce_super_count :
    observe "function go(){let i=0;const p={x:2};const k={toString(){i++;return 'x'}};const a={__proto__:p,f(){super[k]+=3}};a.f();return i}" =
      .done (.ok (num 1)) := by kernel_rfl

theorem keyscoerce_computed_name :
    observe "function go(){let n='';const k={toString(){n+='key';return 'p'}};const t={[k]:(n+='value')};return t.p==='keyvalue'&&n==='keyvalue'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_computed_method :
    observe "function go(){const k={toString(){return 'm'}};const t={[k](){return this}};return t.m()===t&&t.m.name==='m'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_computed_super :
    observe "function go(){const p={get x(){return this.y}};const k={toString(){return 'x'}};const a={__proto__:p,y:42,f(){return super[k]}};return a.f()===42}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_class_once :
    observe "function go(){let n=0;const k={toString(){n++;return 'item'}};class C{[k]=n}const a=new C();const b=new C();return a.item===1&&b.item===1&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_class_static :
    observe "function go(){let s='';const k={toString(){s+='key';return 'p'}};class C{static [k]=(s+='field')}return C.p==='keyfield'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_setter_receiver :
    observe "function go(){const k={toString(){return 'p'}};const a={set p(v){this.x=v}};a[k]=42;return a.x===42}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_string_index :
    observe "function go(){const k={toString(){return 1}};return 'abc'[k]==='b'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_string_hidden :
    observe "function go(){const k={toString(){return 'length'}};return 'abc'[k]===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_string_write :
    observe "function go(){const k={toString(){return 1}};'abc'[k]=4;return true}" =
      .done (.error .typeError) := by kernel_rfl

theorem keyscoerce_delete :
    observe "function go(){const k={toString(){return 'x'}};const a={x:4};return delete a[k]&&!Object.hasOwn(a,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_delete_first :
    observe "function go(){let n=0;const k={toString(){n++;throw 2}};try{delete null[k]}catch(e){return n===0&&e instanceof TypeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_has_own :
    observe "function go(){const k={toString(){return 'p'}};return Object.hasOwn({p:9},k)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_proxy_has :
    observe "function go(){let got='';const k={toString(){return 'p'}};const p=new Proxy({},{has(t,k){got=k;return true}});return k in p&&got==='p'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_in_primitive :
    observe "function go(){let i=0;const k={toString(){i++;return 'x'}};try{k in 1}catch(e){return i===0&&e instanceof TypeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_key_before_descriptor :
    observe "function go(){let s='';const k={toString(){s+='key';return 'p'}};const d={get value(){s+='value';return s}};const a={};Object.defineProperty(a,k,d);return a.p==='keyvalue'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_descriptor_lookup :
    observe "function go(){const k={toString(){return 'q'}};const a={q:2};return Object.getOwnPropertyDescriptor(a,k).value===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_reflect :
    observe "function go(){const k={toString(){return 'q'}};const a={};return Reflect.set(a,k,7)&&Reflect.has(a,k)&&Reflect.get(a,k)===7&&Reflect.deleteProperty(a,k)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_reflect_define :
    observe "function go(){const k={toString(){return 'q'}};const a={};return Reflect.defineProperty(a,k,{value:4})&&Reflect.getOwnPropertyDescriptor(a,k).value===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_bad_target :
    observe "function go(){let i=0;const k={toString(){i++;return 'q'}};try{Reflect.get(0,k)}catch(e){return i===0&&e instanceof TypeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_proto_data :
    observe "function go(){const k={toString(){return '__proto__'}};const a={[k]:4};return Object.hasOwn(a,'__proto__')&&a.__proto__===4&&Object.getPrototypeOf(a)===Object.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_as_array_index :
    observe "function go(){const k={toString(){return 3}};const a=[];a[k]=5;return a.length===4&&a[3]===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_revoked :
    observe "function go(){const k=Proxy.revocable({toString(){return 'a'}},{});k.revoke();return {}[k.proxy]}" =
      .done (.error .typeError) := by kernel_rfl

theorem keyscoerce_failed_conversion :
    observe "function go(){let n=0;const k={toString(){n++;throw 42}};const x={};try{x[k]=2}catch(e){return n===1&&e===42}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem keyscoerce_symbol_name :
    observe "function go(){const k={toString(){return Symbol.toStringTag}};const a={[k]:function(){}};return a[Symbol.toStringTag].name==='[Symbol.toStringTag]'}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.CoercionKeyTests

#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_assignment_rhs
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_read_then_args
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_throwing_rhs
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_null_read
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_null_write
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_null_compound
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_logical_skip
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_second_key
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_update_count
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_super_count
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_computed_name
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_computed_method
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_computed_super
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_class_once
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_class_static
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_setter_receiver
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_string_index
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_string_hidden
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_string_write
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_delete
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_delete_first
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_has_own
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_proxy_has
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_in_primitive
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_key_before_descriptor
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_descriptor_lookup
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_reflect
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_reflect_define
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_bad_target
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_proto_data
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_as_array_index
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_revoked
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_failed_conversion
#print axioms JsProof.Flow.CoercionKeyTests.keyscoerce_symbol_name
