import FlowSpecs
import Test262Reflexivity

/-! Forward strict calls and array-like arguments through the ordinary machine. -/
set_option maxHeartbeats 29000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ForwardTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 640 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem omit_this :
    observe "function go(){return (function(){return this}).call()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem null_receiver :
    observe "function go(){return (function(){return this}).call(null)===null}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem primitive :
    observe "function go(){const f=function(){return this};return f.call(2n)===2n&&f.apply(false,[])===false&&Reflect.apply(f,'x',[])==='x'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem arrow_strict :
    observe "function go(){return (()=>this).call({})===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem arrow_method :
    observe "function go(){const o={get(){return ()=>this}};return o.get().apply(null)===o}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem regular :
    observe "function go(){return f.call(4n,3n,2n)===9n&&f.apply(5n,[7n,11n])===23n}function f(x,y){return this+x+y}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem concise :
    observe "function go(){const o={f(x){return this.n+x}};return o.f.call({n:4n},3n)===7n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_of_method :
    observe "function go(){const f=function(x){return this===x};const o={};return f.call.call(f,o,o)&&f.apply.call(f,o,[o])&&f.call.apply(f,[o,o])}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem unbound :
    observe "function go(){const call=(()=>1).call;call(null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem non_callable_first :
    observe "function go(){const f=()=>0;f.apply.call({},null,{get length(){throw 1n}})}" =
      .done (.error .typeError) := by kernel_rfl

theorem reflect_non_callable :
    observe "function go(){Reflect.apply(null,0,{get length(){throw 1n}})}" =
      .done (.error .typeError) := by kernel_rfl

theorem nullish :
    observe "function go(){const f=x=>x===undefined;return f.apply()&&f.apply(1n,null)&&f.apply(2n,undefined)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_null :
    observe "function go(){Reflect.apply(()=>0,undefined,null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem reflect_missing :
    observe "function go(){Reflect.apply(()=>0,1)}" =
      .done (.error .typeError) := by kernel_rfl

theorem primitive_list :
    observe "function go(){(x=>x).apply(null,'x')}" =
      .done (.error .typeError) := by kernel_rfl

theorem reflect_shadow :
    observe "function go(){const Reflect={v:3n,apply(f){return this.v+f}};return Reflect.apply(5n)===8n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_tdz :
    observe "function go(){Reflect.apply(()=>1,2,[]);const Reflect={}}" =
      .done (.error .referenceError) := by kernel_rfl

theorem extra_apply_args :
    observe "function go(){let n=0n;const f=x=>x;return f.apply(undefined,[++n],++n)===1n&&n===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem target_then_arguments :
    observe "function go(){let n=0n;const o={get f(){++n;return (x,y)=>x===2n&&y===3n}};return o.f.call(null,++n,++n)&&n===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem length_once :
    observe "function go(){let n=0n;const a={get length(){++n;return 2},get 0(){return ++n},get 1(){return ++n}};return ((x,y)=>x===2n&&y===3n).apply(null,a)&&n===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mutate_next :
    observe "function go(){const a={length:2,get 0(){this.length=0;this[1]=41n;return 1n}};return Reflect.apply((x,y)=>x+y,0,a)===42n&&a.length===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherited_index :
    observe "function go(){const p={get 1(){return this.v}};const a={__proto__:p,v:2n,length:2};return ((x,y)=>x===undefined&&y===2n).apply(0,a)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem holes :
    observe "function go(){return ((x,y,z)=>x===undefined&&y===2n&&z===undefined).apply(null,[,2n,])}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem negative_length :
    observe "function go(){return (x=>x===undefined).apply(null,{length:-2,get 0(){throw null}})}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bigint_length :
    observe "function go(){Reflect.apply(()=>0,null,{length:0n})}" =
      .done (.error .typeError) := by kernel_rfl

theorem getter_throw :
    observe "function go(){let n=0n;const reason={};const a={length:3,get 0(){return ++n},get 1(){++n;throw reason},get 2(){n=80n}};try{Reflect.apply(()=>{n=90n},null,a)}catch(e){return e===reason&&n===2n}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem length_throw :
    observe "function go(){let n=0n;try{(()=>++n).apply(null,{get length(){++n;throw undefined},get 0(){n=99n}})}catch(e){return e===undefined&&n===1n}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem target_throw :
    observe "function go(){const a={};const f=function(x){this.x=x;throw this};try{f.apply(a,[4n])}catch(e){return e===a&&a.x===4n}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_identity :
    observe "function go(){const f=()=>1;const g=function(){};return f.call===g.call&&f.apply===g.apply&&f.call!==g.apply&&f.call.name==='call'&&f.call.length===1&&f.apply.name==='apply'&&f.apply.length===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_delete :
    observe "function go(){const f=x=>x;const c=f.call;f.call=function(){return this};return f.call()===f&&delete f.call&&f.call===c&&f.call(null,3n)===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nonextensible :
    observe "function go(){const f=()=>1;Object.preventExtensions(f);f.apply=1}" =
      .done (.error .typeError) := by kernel_rfl

theorem override_accessor :
    observe "function go(){const f=x=>x;Object.defineProperty(f,'apply',{get(){return function(){return this}}});return f.apply()===f}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem borrow_map :
    observe "function go(){const o={length:2,0:1n,1:3n};const a=[].map.call(o,function(x){return this+x},3n);return Array.isArray(a)&&a[0]===4n&&a[1]===6n}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ForwardTests

#print axioms JsProof.Flow.ForwardTests.omit_this
#print axioms JsProof.Flow.ForwardTests.null_receiver
#print axioms JsProof.Flow.ForwardTests.primitive
#print axioms JsProof.Flow.ForwardTests.arrow_strict
#print axioms JsProof.Flow.ForwardTests.arrow_method
#print axioms JsProof.Flow.ForwardTests.regular
#print axioms JsProof.Flow.ForwardTests.concise
#print axioms JsProof.Flow.ForwardTests.method_of_method
#print axioms JsProof.Flow.ForwardTests.unbound
#print axioms JsProof.Flow.ForwardTests.non_callable_first
#print axioms JsProof.Flow.ForwardTests.reflect_non_callable
#print axioms JsProof.Flow.ForwardTests.nullish
#print axioms JsProof.Flow.ForwardTests.reflect_null
#print axioms JsProof.Flow.ForwardTests.reflect_missing
#print axioms JsProof.Flow.ForwardTests.primitive_list
#print axioms JsProof.Flow.ForwardTests.reflect_shadow
#print axioms JsProof.Flow.ForwardTests.reflect_tdz
#print axioms JsProof.Flow.ForwardTests.extra_apply_args
#print axioms JsProof.Flow.ForwardTests.target_then_arguments
#print axioms JsProof.Flow.ForwardTests.length_once
#print axioms JsProof.Flow.ForwardTests.mutate_next
#print axioms JsProof.Flow.ForwardTests.inherited_index
#print axioms JsProof.Flow.ForwardTests.holes
#print axioms JsProof.Flow.ForwardTests.negative_length
#print axioms JsProof.Flow.ForwardTests.bigint_length
#print axioms JsProof.Flow.ForwardTests.getter_throw
#print axioms JsProof.Flow.ForwardTests.length_throw
#print axioms JsProof.Flow.ForwardTests.target_throw
#print axioms JsProof.Flow.ForwardTests.static_identity
#print axioms JsProof.Flow.ForwardTests.shadow_delete
#print axioms JsProof.Flow.ForwardTests.nonextensible
#print axioms JsProof.Flow.ForwardTests.override_accessor
#print axioms JsProof.Flow.ForwardTests.borrow_map
