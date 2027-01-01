import FlowSpecs
import Test262Reflexivity

/-! Error construction, inheritance, message conversion and ordered cause inspection. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ErrorCreationTests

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

theorem built_new :
    observe "function go(){const e=new TypeError('bad',{cause:7});return e.cause===7&&e.message==='bad'&&e.toString()==='TypeError: bad'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem built_call :
    observe "function go(){const e=Error('bad');return Error.isError(e)&&e.constructor===Error}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem built_sub :
    observe "function go(){class E extends Error{}const e=new E('ouch');return e instanceof E&&e instanceof Error&&Error.isError(e)&&e.message==='ouch'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem built_bound :
    observe "function go(){const T=SyntaxError.bind({},'s');const e=new T();return e instanceof T&&e instanceof SyntaxError&&e.message==='s'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem built_cause :
    observe "function go(){let n=0;const c=new Proxy({},{has(){n++;return true},get(){return n}});return new Error(0,c).cause===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_Error :
    observe "function go(){const e=Error();return e instanceof Error&&e instanceof Error&&e.name==='Error'&&e.message===''&&e.constructor===Error&&Error.isError(e)&&!Error.isError(Error.prototype)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_EvalError :
    observe "function go(){const e=EvalError();return e instanceof EvalError&&e instanceof Error&&e.name==='EvalError'&&e.message===''&&e.constructor===EvalError&&Error.isError(e)&&!Error.isError(EvalError.prototype)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_RangeError :
    observe "function go(){const e=RangeError();return e instanceof RangeError&&e instanceof Error&&e.name==='RangeError'&&e.message===''&&e.constructor===RangeError&&Error.isError(e)&&!Error.isError(RangeError.prototype)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_ReferenceError :
    observe "function go(){const e=ReferenceError();return e instanceof ReferenceError&&e instanceof Error&&e.name==='ReferenceError'&&e.message===''&&e.constructor===ReferenceError&&Error.isError(e)&&!Error.isError(ReferenceError.prototype)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_SyntaxError :
    observe "function go(){const e=SyntaxError();return e instanceof SyntaxError&&e instanceof Error&&e.name==='SyntaxError'&&e.message===''&&e.constructor===SyntaxError&&Error.isError(e)&&!Error.isError(SyntaxError.prototype)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_TypeError :
    observe "function go(){const e=TypeError();return e instanceof TypeError&&e instanceof Error&&e.name==='TypeError'&&e.message===''&&e.constructor===TypeError&&Error.isError(e)&&!Error.isError(TypeError.prototype)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_URIError :
    observe "function go(){const e=URIError();return e instanceof URIError&&e instanceof Error&&e.name==='URIError'&&e.message===''&&e.constructor===URIError&&Error.isError(e)&&!Error.isError(URIError.prototype)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_descriptor :
    observe "function go(){const e=Error('fail');const d=Object.getOwnPropertyDescriptor(e,'message');return d.value==='fail'&&d.writable&&!d.enumerable&&d.configurable}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_cause_descriptor :
    observe "function go(){const e=new Error('fail',{cause:undefined});const d=Object.getOwnPropertyDescriptor(e,'cause');return d.value===undefined&&d.writable&&!d.enumerable&&d.configurable}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_undefined :
    observe "function go(){const e=Error(undefined,{});return !Object.hasOwn(e,'message')&&!Object.hasOwn(e,'cause')&&e.toString()==='Error'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_cause_alone :
    observe "function go(){const x={};const e=Error(undefined,{cause:x});return e.cause===x&&!Object.hasOwn(e,'message')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_inherited_cause :
    observe "function go(){let n=0;const p={get cause(){n++;return this.value}};const opt={__proto__:p,value:9};const x=Error('x',opt);return n===1&&x.cause===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_replaced :
    observe "function go(){let n=0;const p=new Proxy({},{has(t,k){n=1;t.cause='new';return true},get(t,k,r){n++;return t[k]}});const e=TypeError('x',p);return n===2&&e.cause==='new'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_absence :
    observe "function go(){let n=0;const opt=new Proxy({cause:9},{has(){n++;return false},get(){n++;return 3}});const e=Error('x',opt);return n===1&&!Object.hasOwn(e,'cause')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_abrupt_has :
    observe "function go(){let n=0;const p=new Proxy({},{has(){n=1;throw 3},get(){n++;return 2}});try{new Error('x',p)}catch(e){return e===3&&n===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_abrupt_get :
    observe "function go(){let n=0;const v={};const p={get cause(){n=1;throw v}};try{new RangeError('x',p)}catch(e){return e===v&&n===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_message_before_cause :
    observe "function go(){let n=0;const opt={get cause(){n++;return 1}};try{new Error(Symbol.hasInstance,opt)}catch(e){return e instanceof TypeError&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_nonobject_options :
    observe "function go(){return !Object.hasOwn(Error(7,'str'),'cause')&&Error(7).message==='7'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_message_bool :
    observe "function go(){return Error(true).message==='true'&&TypeError(false).message==='false'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_message_bigint :
    observe "function go(){return Error(-42n).message==='-42'&&EvalError(null).message==='null'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_delete :
    observe "function go(){const e=new URIError('x',{cause:1});return delete e.message&&delete e.cause&&e.toString()==='URIError'&&!('cause' in e)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_reprototyped :
    observe "function go(){const x=Error('x');Object.setPrototypeOf(x,{});return Error.isError(x)&&!(x instanceof Error)&&x.message==='x'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_replaced_prototype :
    observe "function go(){const x=Error('x');Object.setPrototypeOf(x,RangeError.prototype);return x instanceof RangeError&&x.toString()==='RangeError: x'&&Error.isError(x)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_reflect :
    observe "function go(){const f=function(){};const e=Reflect.construct(TypeError,['x'],f);return Object.getPrototypeOf(e)===f.prototype&&e instanceof f&&!(e instanceof Error)&&Error.isError(e)&&e.message==='x'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_fallback :
    observe "function go(){const f=function(){};f.prototype=3;const e=Reflect.construct(TypeError,['x'],f);return Object.getPrototypeOf(e)===TypeError.prototype&&e instanceof Error}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_target_proxy :
    observe "function go(){let n=0;const p={};const f=new Proxy(function(){},{get(t,k){if(k==='prototype'){n++;return p}return t[k]}});const e=Reflect.construct(Error,[3],f);return n===1&&Object.getPrototypeOf(e)===p&&Error.isError(e)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_proto_abrupt :
    observe "function go(){let n=0;const f=new Proxy(function(){},{get(){n++;throw 2}});try{Reflect.construct(Error,[0,{get cause(){n++}}],f)}catch(e){return n===1&&e===2}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_class :
    observe "function go(){class Bad extends SyntaxError{code=42;constructor(x){super('unexpected',{cause:x})}}const v={};const e=new Bad(v);return e.code===42&&e.cause===v&&e instanceof Bad&&e instanceof SyntaxError&&e instanceof Error&&e.toString()==='SyntaxError: unexpected'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_bound_cause :
    observe "function go(){const c={};const B=RangeError.bind(null,'oops',{cause:c});const e=B();return e.cause===c&&e instanceof B&&e.message==='oops'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_proxied :
    observe "function go(){const P=new Proxy(TypeError,{});const e=new P('msg');return e instanceof P&&e instanceof TypeError&&e.message==='msg'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_call_receiver :
    observe "function go(){const x={};const e=Error.call(x,'msg');return e!==x&&e instanceof Error&&!Object.hasOwn(x,'message')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_metadata :
    observe "function go(){return TypeError.length===1&&Error.name==='Error'&&Error.prototype.toString.length===0&&Error.isError.name==='isError'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_protected :
    observe "function go(){const d=Object.getOwnPropertyDescriptor(TypeError,'prototype');return d.value===TypeError.prototype&&!d.configurable&&!d.enumerable&&!d.writable}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_shadow :
    observe "function go(){const Error=function(x){this.message=x+1};const e=new Error(3);return e instanceof Error&&e.message===4&&!(e instanceof TypeError)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem build_early_reference :
    observe "function go(){try{let TypeError=new TypeError()}catch(e){return e instanceof ReferenceError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ErrorCreationTests

#print axioms JsProof.Flow.ErrorCreationTests.built_new
#print axioms JsProof.Flow.ErrorCreationTests.built_call
#print axioms JsProof.Flow.ErrorCreationTests.built_sub
#print axioms JsProof.Flow.ErrorCreationTests.built_bound
#print axioms JsProof.Flow.ErrorCreationTests.built_cause
#print axioms JsProof.Flow.ErrorCreationTests.build_Error
#print axioms JsProof.Flow.ErrorCreationTests.build_EvalError
#print axioms JsProof.Flow.ErrorCreationTests.build_RangeError
#print axioms JsProof.Flow.ErrorCreationTests.build_ReferenceError
#print axioms JsProof.Flow.ErrorCreationTests.build_SyntaxError
#print axioms JsProof.Flow.ErrorCreationTests.build_TypeError
#print axioms JsProof.Flow.ErrorCreationTests.build_URIError
#print axioms JsProof.Flow.ErrorCreationTests.build_descriptor
#print axioms JsProof.Flow.ErrorCreationTests.build_cause_descriptor
#print axioms JsProof.Flow.ErrorCreationTests.build_undefined
#print axioms JsProof.Flow.ErrorCreationTests.build_cause_alone
#print axioms JsProof.Flow.ErrorCreationTests.build_inherited_cause
#print axioms JsProof.Flow.ErrorCreationTests.build_replaced
#print axioms JsProof.Flow.ErrorCreationTests.build_absence
#print axioms JsProof.Flow.ErrorCreationTests.build_abrupt_has
#print axioms JsProof.Flow.ErrorCreationTests.build_abrupt_get
#print axioms JsProof.Flow.ErrorCreationTests.build_message_before_cause
#print axioms JsProof.Flow.ErrorCreationTests.build_nonobject_options
#print axioms JsProof.Flow.ErrorCreationTests.build_message_bool
#print axioms JsProof.Flow.ErrorCreationTests.build_message_bigint
#print axioms JsProof.Flow.ErrorCreationTests.build_delete
#print axioms JsProof.Flow.ErrorCreationTests.build_reprototyped
#print axioms JsProof.Flow.ErrorCreationTests.build_replaced_prototype
#print axioms JsProof.Flow.ErrorCreationTests.build_reflect
#print axioms JsProof.Flow.ErrorCreationTests.build_fallback
#print axioms JsProof.Flow.ErrorCreationTests.build_target_proxy
#print axioms JsProof.Flow.ErrorCreationTests.build_proto_abrupt
#print axioms JsProof.Flow.ErrorCreationTests.build_class
#print axioms JsProof.Flow.ErrorCreationTests.build_bound_cause
#print axioms JsProof.Flow.ErrorCreationTests.build_proxied
#print axioms JsProof.Flow.ErrorCreationTests.build_call_receiver
#print axioms JsProof.Flow.ErrorCreationTests.build_metadata
#print axioms JsProof.Flow.ErrorCreationTests.build_protected
#print axioms JsProof.Flow.ErrorCreationTests.build_shadow
#print axioms JsProof.Flow.ErrorCreationTests.build_early_reference
