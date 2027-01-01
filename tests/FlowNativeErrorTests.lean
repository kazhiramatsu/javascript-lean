import FlowSpecs
import Test262Reflexivity

/-! Catch bindings preserve identity, lexical state, native types and abrupt control flow. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.NativeErrorTests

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

theorem fault_bound_type :
    observe "function go(){try{null.x}catch(e){return e instanceof TypeError&&e instanceof Error&&e.name==='TypeError'&&e.constructor===TypeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fault_reference :
    observe "function go(){try{let x=x}catch(e){return e instanceof ReferenceError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fault_range :
    observe "function go(){try{1n/0n}catch(e){return e instanceof RangeError&&e.constructor===RangeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fault_setter :
    observe "function go(){const e=Error();e.foo=1;e.name='B';return Object.hasOwn(e,'foo')&&e.toString()==='B'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fault_type_error :
    observe "function go(){return TypeError.isError(new TypeError())}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fault_no_proto :
    observe "function go(){const e=Object.create(Error.prototype);return !Error.isError(e)&&e instanceof Error}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_reference :
    observe "function go(){try{const x=x}catch(e){return e.name==='ReferenceError'&&e.constructor===ReferenceError&&e instanceof Error}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_range :
    observe "function go(){try{const a=[];a.length=1/2}catch(e){return e instanceof RangeError&&!(e instanceof TypeError)}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_assignment :
    observe "function go(){try{const x=1;x=2}catch(e){return e instanceof TypeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_identity :
    observe "function go(){let x;try{null.x}catch(e){x=e}try{null.x}catch(e){return e!==x&&Object.getPrototypeOf(e)===Object.getPrototypeOf(x)}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_rethrow :
    observe "function go(){let x;try{try{null.y}catch(e){x=e;e.id=4;throw e}}catch(e){return x===e&&e.id===4&&e instanceof TypeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_closure :
    observe "function go(){let read;try{null.f()}catch(e){read=()=>e}return read()===read()&&Error.isError(read())}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_capture_assignment :
    observe "function go(){let read;try{null.x}catch(e){const a=e;read=()=>a===e;e=0}return !read()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_shadow :
    observe "function go(){const TypeError=function(){};try{null.x}catch(e){return !(e instanceof TypeError)&&e.name==='TypeError'&&e instanceof Error}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_shadow_error :
    observe "function go(){const Error={isError(x){return false}};try{null.x}catch(e){return !Error.isError(e)&&e instanceof TypeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_finalizer :
    observe "function go(){let x=0;try{try{x=1;1n/0n}finally{x=2}}catch(e){return x===2&&e instanceof RangeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_override :
    observe "function go(){try{try{null.a}finally{1n/0n}}catch(e){return e instanceof RangeError&&!(e instanceof TypeError)}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_skip :
    observe "function go(){let x=1;try{null.f()}catch{x=2}return x===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_value :
    observe "function go(){const o={};try{throw o}catch(e){return e===o&&!Error.isError(e)}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_undefined :
    observe "function go(){try{throw undefined}catch(e){return e===undefined&&!Error.isError(e)}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_sentinel :
    observe "function go(){try{throw TypeError}catch(e){return e===TypeError&&!Error.isError(e)}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_getter :
    observe "function go(){let n=0;const x={get a(){n=3;return null.a}};try{x.a}catch(e){return e instanceof TypeError&&n===3}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_proxy :
    observe "function go(){const p=new Proxy({},{get(){return 3n/0n}});try{p.a}catch(e){return e instanceof RangeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_revoked :
    observe "function go(){const a=Proxy.revocable({},{});a.revoke();try{a.proxy.x}catch(e){return Error.isError(e)&&e.name==='TypeError'}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_bad_class :
    observe "function go(){class C{#x=3;read(y){return y.#x}}try{new C().read({})}catch(e){return e instanceof TypeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_changed_proto :
    observe "function go(){try{1n/0n}catch(e){Object.setPrototypeOf(e,null);return Error.isError(e)&&!(e instanceof RangeError)&&e.name===undefined}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_inherit :
    observe "function go(){try{null.x}catch(e){const x=Object.create(e);return x instanceof TypeError&&!Error.isError(x)&&x.name==='TypeError'}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_proxy_label :
    observe "function go(){try{null.x}catch(e){const p=new Proxy(e,{});return !Error.isError(p)&&p instanceof TypeError&&p.name==='TypeError'}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_forged :
    observe "function go(){const x={__proto__:TypeError.prototype};return x instanceof Error&&x instanceof TypeError&&!Error.isError(x)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_substitution :
    observe "function go(){try{null.x}catch(e){e.name='A';e.constructor=RangeError;return e.name==='A'&&e instanceof TypeError&&e.constructor===RangeError&&Error.isError(e)}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_readonly :
    observe "function go(){try{null.x}catch(e){Object.defineProperty(e,'n',{value:8});return !Reflect.set(e,'n',7)&&e.n===8}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_fields :
    observe "function go(){try{null.x}catch(e){e.x=4;return 'name' in e&&Object.hasOwn(e,'x')&&!Object.hasOwn(e,'name')&&delete e.x&&e.x===undefined}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_no_extension :
    observe "function go(){try{null.x}catch(e){Object.preventExtensions(e);return !Object.isExtensible(e)&&!Reflect.set(e,'x',1)}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_hidden_owner :
    observe "function go(){try{null.x}catch(e){return Object.getOwnPropertyDescriptor(e,'name')===undefined&&Object.getPrototypeOf(e).name==='TypeError'}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem native_same_realm :
    observe "function go(){return Object.getPrototypeOf(TypeError)===Error&&Object.getPrototypeOf(TypeError.prototype)===Error.prototype&&Object.getPrototypeOf(Error)===Object.getPrototypeOf(go)}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.NativeErrorTests

#print axioms JsProof.Flow.NativeErrorTests.fault_bound_type
#print axioms JsProof.Flow.NativeErrorTests.fault_reference
#print axioms JsProof.Flow.NativeErrorTests.fault_range
#print axioms JsProof.Flow.NativeErrorTests.fault_setter
#print axioms JsProof.Flow.NativeErrorTests.fault_type_error
#print axioms JsProof.Flow.NativeErrorTests.fault_no_proto
#print axioms JsProof.Flow.NativeErrorTests.native_reference
#print axioms JsProof.Flow.NativeErrorTests.native_range
#print axioms JsProof.Flow.NativeErrorTests.native_assignment
#print axioms JsProof.Flow.NativeErrorTests.native_identity
#print axioms JsProof.Flow.NativeErrorTests.native_rethrow
#print axioms JsProof.Flow.NativeErrorTests.native_closure
#print axioms JsProof.Flow.NativeErrorTests.native_capture_assignment
#print axioms JsProof.Flow.NativeErrorTests.native_shadow
#print axioms JsProof.Flow.NativeErrorTests.native_shadow_error
#print axioms JsProof.Flow.NativeErrorTests.native_finalizer
#print axioms JsProof.Flow.NativeErrorTests.native_override
#print axioms JsProof.Flow.NativeErrorTests.native_skip
#print axioms JsProof.Flow.NativeErrorTests.native_value
#print axioms JsProof.Flow.NativeErrorTests.native_undefined
#print axioms JsProof.Flow.NativeErrorTests.native_sentinel
#print axioms JsProof.Flow.NativeErrorTests.native_getter
#print axioms JsProof.Flow.NativeErrorTests.native_proxy
#print axioms JsProof.Flow.NativeErrorTests.native_revoked
#print axioms JsProof.Flow.NativeErrorTests.native_bad_class
#print axioms JsProof.Flow.NativeErrorTests.native_changed_proto
#print axioms JsProof.Flow.NativeErrorTests.native_inherit
#print axioms JsProof.Flow.NativeErrorTests.native_proxy_label
#print axioms JsProof.Flow.NativeErrorTests.native_forged
#print axioms JsProof.Flow.NativeErrorTests.native_substitution
#print axioms JsProof.Flow.NativeErrorTests.native_readonly
#print axioms JsProof.Flow.NativeErrorTests.native_fields
#print axioms JsProof.Flow.NativeErrorTests.native_no_extension
#print axioms JsProof.Flow.NativeErrorTests.native_hidden_owner
#print axioms JsProof.Flow.NativeErrorTests.native_same_realm
