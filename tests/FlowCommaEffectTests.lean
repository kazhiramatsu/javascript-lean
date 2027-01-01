import FlowSpecs
import Test262Reflexivity

/-! GetValue, lost receivers, retained writes and abrupt completions. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.CommaEffectTests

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

theorem comma_receiver :
    observe "function go(){const a={f(){return this}};return (a.f)()===a&&(0,a.f)()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_getter :
    observe "function go(){let n=0;const a={get f(){n++;return function(){return this}}};return (n++,a.f)()===undefined&&n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_captured :
    observe "function go(){let n=0;const a={f(){return n}};const f=(n++,a.f);a.f=()=>42;return f()===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_no_coerce :
    observe "function go(){const a={get valueOf(){throw 10},get toString(){throw 1}};return (a,true)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_throw_left :
    observe "function go(){let n=0;const a={get f(){n++;throw a}};try{return (a.f,n++)}catch(e){return e===a&&n===1}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_throw_right :
    observe "function go(){let n=0;const a={get f(){n++;throw a}};try{return (n+=2,a.f)}catch(e){return e===a&&n===3}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_throw_stmt :
    observe "function go(){let n=0;const a={};try{throw n++,a}catch(e){return e===a&&n===1}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_delete :
    observe "function go(){let n=0;const a={get x(){n++;return 1}};return delete (0,a.x)&&n===1&&Object.hasOwn(a,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_delete_local :
    observe "function go(){let n=0;return delete (n++,n)&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_no_delete :
    observe "function go(){const a={};Object.defineProperty(a,'x',{value:3});return delete (false,a.x)&&a.x===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_proxy :
    observe "function go(){let seen='';const p=new Proxy({f(){return this}},{get(t,k,r){seen+='g';return Reflect.get(t,k,r)},deleteProperty(){throw 1}});return (0,p.f)()===undefined&&delete (0,p.f)&&seen==='gg'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_super :
    observe "function go(){const a={x:8,f(){return this}};const b={__proto__:a,m(){let n=0;return super[n++,'x']===8&&n===1&&(0,super.f)()===undefined}};return b.m()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_private :
    observe "function go(){class A{#f(){return this} m(){return (0,this.#f)()===undefined}}return new A().m()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_closure :
    observe "function go(){let x=0;const f=()=> (x++,x);return f()===1&&f()===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_invoke_error :
    observe "function go(){let n=0;try{(n++,0)(n++)}catch(e){return n===2&&e instanceof TypeError}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_first_read :
    observe "function go(){let n=0;try{(null.f,n++)}catch(e){return n===0&&e instanceof TypeError}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_tdz :
    observe "function go(){let n=0;try{(x,n++);let x=1}catch(e){return n===0&&e instanceof ReferenceError}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_finally :
    observe "function go(){let n=0;const f=()=>{try{return n+=2,n}finally{n++}};return f()===2&&n===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_cond_method :
    observe "function go(){const o={f(){return this}};return ((1,0)?o.f:o.f)()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_new :
    observe "function go(){const F=function(x){this.x=x};const a=new (0,F)(42);return a.x===42}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_symbol :
    observe "function go(){const k=Symbol.hasInstance;const o={[k]:2};return o[0,k]===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_delete_error :
    observe "function go(){let n=0;const o={get x(){n++;throw 3}};try{delete (0,o.x)}catch(e){return e===3&&n===1}}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.CommaEffectTests

#print axioms JsProof.Flow.CommaEffectTests.comma_receiver
#print axioms JsProof.Flow.CommaEffectTests.comma_getter
#print axioms JsProof.Flow.CommaEffectTests.comma_captured
#print axioms JsProof.Flow.CommaEffectTests.comma_no_coerce
#print axioms JsProof.Flow.CommaEffectTests.comma_throw_left
#print axioms JsProof.Flow.CommaEffectTests.comma_throw_right
#print axioms JsProof.Flow.CommaEffectTests.comma_throw_stmt
#print axioms JsProof.Flow.CommaEffectTests.comma_delete
#print axioms JsProof.Flow.CommaEffectTests.comma_delete_local
#print axioms JsProof.Flow.CommaEffectTests.comma_no_delete
#print axioms JsProof.Flow.CommaEffectTests.comma_proxy
#print axioms JsProof.Flow.CommaEffectTests.comma_super
#print axioms JsProof.Flow.CommaEffectTests.comma_private
#print axioms JsProof.Flow.CommaEffectTests.comma_closure
#print axioms JsProof.Flow.CommaEffectTests.comma_invoke_error
#print axioms JsProof.Flow.CommaEffectTests.comma_first_read
#print axioms JsProof.Flow.CommaEffectTests.comma_tdz
#print axioms JsProof.Flow.CommaEffectTests.comma_finally
#print axioms JsProof.Flow.CommaEffectTests.comma_cond_method
#print axioms JsProof.Flow.CommaEffectTests.comma_new
#print axioms JsProof.Flow.CommaEffectTests.comma_symbol
#print axioms JsProof.Flow.CommaEffectTests.comma_delete_error
