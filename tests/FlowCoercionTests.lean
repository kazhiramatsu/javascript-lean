import FlowSpecs
import Test262Reflexivity

/-! Ordinary and exotic ToPrimitive, method lookup effects and ordered failure. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.CoercionTests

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

theorem coerce_plain :
    observe "function go(){return ({}+'')==='[object Object]'&&Object.prototype.valueOf.call(Object.prototype)===Object.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_hint :
    observe "function go(){let log='';const a={ [Symbol.toPrimitive](h){log+=h;return 2}};return a+1===3&&log==='default'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_value_first :
    observe "function go(){const a={valueOf(){this.key=4;return this},toString(){return this.key}};return a+5===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_symbol_key :
    observe "function go(){let n=0;const k={ [Symbol.toPrimitive](h){n++;return Symbol.hasInstance}};const a={[k]:1};return a[Symbol.hasInstance]===1&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_plus :
    observe "function go(){const a={valueOf(){return 'Hello'}};return a+1==='Hello1'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_class :
    observe "function go(){class A{[Symbol.toPrimitive](h){return h}}return new A()+''==='default'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_proto :
    observe "function go(){const t={};return Object.getOwnPropertyDescriptor(Object.prototype,'toString').value===t.toString}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_null :
    observe "function go(){const x={__proto__:null};return x+2}" =
      .done (.error .typeError) := by kernel_rfl

theorem coerce_proxy :
    observe "function go(){let bits=0;const p=new Proxy({valueOf(){return 42}},{get(t,k,r){bits++;return Reflect.get(t,k,r)}});return p+1===43&&bits===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_fnname :
    observe "function go(){const t={ [Symbol.toPrimitive](){return 2}};return t[Symbol.toPrimitive].name==='[Symbol.toPrimitive]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_number_hint :
    observe "function go(){const a={[Symbol.toPrimitive](h){if(h==='number')return 3;throw h}};return -a===-3&&a<4&&a>2&&a*3===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_string_hint :
    observe "function go(){const k={[Symbol.toPrimitive](h){return h}};return {string:42}[k]===42&&Error(k).message==='string'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_array_inherited_hook :
    observe "function go(){const a=[1];a[Symbol.toPrimitive]=function(h){return this[0]+h};return a+''==='1default'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_getter_hook :
    observe "function go(){let n='';const t={get [Symbol.toPrimitive](){n+='a';return function(h){n+=h;return this.x}},x:5};return t+1===6&&n==='adefault'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_exotic_object :
    observe "function go(){const t={[Symbol.toPrimitive](){return {}},valueOf(){return 0}};return t+1}" =
      .done (.error .typeError) := by kernel_rfl

theorem coerce_exotic_noncallable :
    observe "function go(){const t={[Symbol.toPrimitive]:13,valueOf(){return 0}};return t+1}" =
      .done (.error .typeError) := by kernel_rfl

theorem coerce_exotic_null :
    observe "function go(){return ({[Symbol.toPrimitive]:null,valueOf(){return 2}})+1===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_exotic_void :
    observe "function go(){return ({[Symbol.toPrimitive]:undefined,toString(){return 'x'}})+1==='x1'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_getter_failure :
    observe "function go(){let visits=0;const a={get [Symbol.toPrimitive](){visits++;throw this},valueOf(){visits++}};try{a+0}catch(e){return e===a&&visits===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_call_failure :
    observe "function go(){const a={x:0,[Symbol.toPrimitive](){this.x++;throw 42},toString(){this.x++}};try{-a}catch(e){return e===42&&a.x===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_no_retry :
    observe "function go(){let changed=0;const a={[Symbol.toPrimitive](){changed++;return this},toString(){changed++}};try{-a}catch(e){return e instanceof TypeError&&changed===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_ordinary_success :
    observe "function go(){const t={valueOf(){return 2},get toString(){throw 1}};return t+0===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_ordinary_replaces :
    observe "function go(){const a={valueOf(){this.toString=()=>42;return {}},toString(){return 0}};return a+0===42}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_ordinary_inherited :
    observe "function go(){const p={valueOf(){return this.x}};const a={__proto__:p,x:3};return 5*a===15}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_ordinary_getter_changes :
    observe "function go(){const a={get valueOf(){this.toString=()=>42;return 0}};return 1+a===43}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_ordinary_both_objects :
    observe "function go(){return -({valueOf(){return {}},toString(){return this}})}" =
      .done (.error .typeError) := by kernel_rfl

theorem coerce_ordinary_both_missing :
    observe "function go(){return ({valueOf:0,toString:0})+1}" =
      .done (.error .typeError) := by kernel_rfl

theorem coerce_ordinary_noncallable :
    observe "function go(){return ({valueOf:1,toString(){return 2}})+3===5}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_ordinary_null_key :
    observe "function go(){const x={__proto__:null,toString(){return 'p'}};return {p:3}[x]===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_ordinary_fallback :
    observe "function go(){const a={toString(){this.q='ok';return this},valueOf(){return this.q}};return Error(a).message==='ok'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_string_abrupt :
    observe "function go(){const t={toString(){throw 'x'},valueOf(){throw 'y'}};try{Error(t)}catch(e){return e==='x'}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_symbol_to_error :
    observe "function go(){const k={[Symbol.toPrimitive](){return Symbol.toStringTag}};return Error(k)}" =
      .done (.error .typeError) := by kernel_rfl

theorem coerce_symbol_to_number :
    observe "function go(){return -({valueOf(){return Symbol.toPrimitive}})}" =
      .done (.error .typeError) := by kernel_rfl

theorem coerce_shadow :
    observe "function go(){const Symbol={toPrimitive:'m',toStringTag:'p'};const x={[Symbol.toPrimitive](){return 5},[Symbol.toStringTag]:'q'};return x.m()===5&&x.p==='q'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_brackets :
    observe "function go(){const t={ [Symbol['toPrimitive']](h){return h}};return t+''==='default'&&Symbol['toStringTag']===Symbol.toStringTag}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_temporal_dead_zone :
    observe "function go(){const k=Symbol.toPrimitive;const Symbol={};return k}" =
      .done (.error .referenceError) := by kernel_rfl

theorem coerce_immutable :
    observe "function go(){Symbol.toPrimitive=3;return true}" =
      .done (.error .typeError) := by kernel_rfl

theorem coerce_delete_immutable :
    observe "function go(){return delete Symbol.toStringTag}" =
      .done (.error .typeError) := by kernel_rfl

theorem coerce_different_ids :
    observe "function go(){return Symbol.toPrimitive!==Symbol.hasInstance&&Symbol.toStringTag!==Symbol.hasInstance&&Symbol.toStringTag!==Symbol.toPrimitive}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_method_name_getter :
    observe "function go(){const t={get [Symbol.toPrimitive](){return null}};return Object.getOwnPropertyDescriptor(t,Symbol.toPrimitive).get.name==='get [Symbol.toPrimitive]'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem coerce_method_name_class :
    observe "function go(){class C{[Symbol.toPrimitive]=()=>3}return new C()[Symbol.toPrimitive].name==='[Symbol.toPrimitive]'}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.CoercionTests

#print axioms JsProof.Flow.CoercionTests.coerce_plain
#print axioms JsProof.Flow.CoercionTests.coerce_hint
#print axioms JsProof.Flow.CoercionTests.coerce_value_first
#print axioms JsProof.Flow.CoercionTests.coerce_symbol_key
#print axioms JsProof.Flow.CoercionTests.coerce_plus
#print axioms JsProof.Flow.CoercionTests.coerce_class
#print axioms JsProof.Flow.CoercionTests.coerce_proto
#print axioms JsProof.Flow.CoercionTests.coerce_null
#print axioms JsProof.Flow.CoercionTests.coerce_proxy
#print axioms JsProof.Flow.CoercionTests.coerce_fnname
#print axioms JsProof.Flow.CoercionTests.coerce_number_hint
#print axioms JsProof.Flow.CoercionTests.coerce_string_hint
#print axioms JsProof.Flow.CoercionTests.coerce_array_inherited_hook
#print axioms JsProof.Flow.CoercionTests.coerce_getter_hook
#print axioms JsProof.Flow.CoercionTests.coerce_exotic_object
#print axioms JsProof.Flow.CoercionTests.coerce_exotic_noncallable
#print axioms JsProof.Flow.CoercionTests.coerce_exotic_null
#print axioms JsProof.Flow.CoercionTests.coerce_exotic_void
#print axioms JsProof.Flow.CoercionTests.coerce_getter_failure
#print axioms JsProof.Flow.CoercionTests.coerce_call_failure
#print axioms JsProof.Flow.CoercionTests.coerce_no_retry
#print axioms JsProof.Flow.CoercionTests.coerce_ordinary_success
#print axioms JsProof.Flow.CoercionTests.coerce_ordinary_replaces
#print axioms JsProof.Flow.CoercionTests.coerce_ordinary_inherited
#print axioms JsProof.Flow.CoercionTests.coerce_ordinary_getter_changes
#print axioms JsProof.Flow.CoercionTests.coerce_ordinary_both_objects
#print axioms JsProof.Flow.CoercionTests.coerce_ordinary_both_missing
#print axioms JsProof.Flow.CoercionTests.coerce_ordinary_noncallable
#print axioms JsProof.Flow.CoercionTests.coerce_ordinary_null_key
#print axioms JsProof.Flow.CoercionTests.coerce_ordinary_fallback
#print axioms JsProof.Flow.CoercionTests.coerce_string_abrupt
#print axioms JsProof.Flow.CoercionTests.coerce_symbol_to_error
#print axioms JsProof.Flow.CoercionTests.coerce_symbol_to_number
#print axioms JsProof.Flow.CoercionTests.coerce_shadow
#print axioms JsProof.Flow.CoercionTests.coerce_brackets
#print axioms JsProof.Flow.CoercionTests.coerce_temporal_dead_zone
#print axioms JsProof.Flow.CoercionTests.coerce_immutable
#print axioms JsProof.Flow.CoercionTests.coerce_delete_immutable
#print axioms JsProof.Flow.CoercionTests.coerce_different_ids
#print axioms JsProof.Flow.CoercionTests.coerce_method_name_getter
#print axioms JsProof.Flow.CoercionTests.coerce_method_name_class
