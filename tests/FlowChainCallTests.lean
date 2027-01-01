import FlowSpecs
import Test262Reflexivity

/-! Retained call receivers and argument order across ordinary, private, super and proxy links. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ChainCallTests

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

theorem skipped_args :
    observe "function go(){let i=0; return null?.(i++)===undefined && i===0;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem empty_callee :
    observe "function go(){return undefined?.()===undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem missing_method :
    observe "function go(){return ({})?.missing?.() === undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem false_callable :
    observe "function go(){let n=0;try{false?.(n++);}catch(e){return n===1;}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem argument_before_throw :
    observe "function go(){let x={f:0};try{x?.f((()=>{throw 3;})());}catch(e){return e===3;} return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method :
    observe "function go(){let o={x:1,f(){return this.x;}};return o?.f()===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_call :
    observe "function go(){let o={x:1,f(){return this.x;}};return o.f?.()===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem computed_method :
    observe "function go(){let o={f(){return this;}};return o?.['f']?.()===o;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem paren_keeps_receiver :
    observe "function go(){let o={f(){return this;}};return (o?.f)()===o;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem paren_guards :
    observe "function go(){let o={f(){return this;}};return (o?.f)?.()===o;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_discards :
    observe "function go(){let o={f(){return this;}};return (0,o?.f)?.()===undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bare_function :
    observe "function go(){const f=function(){return this;};return f?.()===undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem replacement :
    observe "function go(){let o={x:9,f(a){return this.x+a;}}; return o.f?.((o.f=null,4))===13&&o.f===null;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_once :
    observe "function go(){let i=0;let o={get f(){i++;return function(x){return this===o&&x===2;};}};return o.f?.(++i)&&i===2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_chain :
    observe "function go(){let i=0;let o={get f(){i++;return function(x){return this===o&&x===2;};}};return o?.f?.(++i)&&i===2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem null_after_get :
    observe "function go(){let i=0;const o={get x(){i++;return null;}};return o?.x?.(i++).z===undefined&&i===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_throws :
    observe "function go(){let i=0;const o={get x(){i++;throw 1;}};try{o?.x?.(i++);}catch(e){return i===1&&e===1;}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem group_throws :
    observe "function go(){return (null?.f)();}" =
      .done (.error .typeError) := by kernel_rfl

theorem invoke_throws :
    observe "function go(){let o={f(){throw 2;}};try{o?.f().x;}catch(e){return e===2;}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem second_call :
    observe "function go(){let o={f(){return function(){return this;};}};return o?.f()()===undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem returns_null :
    observe "function go(){const f=()=>null;return f?.()?.x===undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem construct_result :
    observe "function go(){const o={F:function(x){this.x=x;}};return new (o?.F)(42).x===42;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem constructed_base :
    observe "function go(){const F=function(x){this.x=x;};return new F(9)?.x===9;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem function_proxy :
    observe "function go(){let i=0;const f=new Proxy(function(){},{apply(t,r,a){i++;return r.x+a[0];}});const o={x:3,f:f};return o?.f?.(5)===8&&i===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem read_proxy :
    observe "function go(){let n=0;const o=new Proxy({f(){return this;}},{get(t,k,r){n++;return t[k];}});return o?.f?.()===o&&n===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem super_call :
    observe "function go(){class A{f(){return this;}} class B extends A{g(){return super.f?.();}} const o=new B();return o.g()===o;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem private_receiver :
    observe "function go(){class A{#f(){return this;}g(x){return x?.#f?.();}}let o=new A();return o.g(o)===o&&o.g(null)===undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem private_brand :
    observe "function go(){class A{#x=1;read(o){return o?.#x;}}return new A().read({});}" =
      .done (.error .typeError) := by kernel_rfl

theorem private_read :
    observe "function go(){class A{#x=1;read(o){return o?.#x;}}const a=new A();return a.read(null)===undefined&&a.read(a)===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ChainCallTests

#print axioms JsProof.Flow.ChainCallTests.skipped_args
#print axioms JsProof.Flow.ChainCallTests.empty_callee
#print axioms JsProof.Flow.ChainCallTests.missing_method
#print axioms JsProof.Flow.ChainCallTests.false_callable
#print axioms JsProof.Flow.ChainCallTests.argument_before_throw
#print axioms JsProof.Flow.ChainCallTests.method
#print axioms JsProof.Flow.ChainCallTests.method_call
#print axioms JsProof.Flow.ChainCallTests.computed_method
#print axioms JsProof.Flow.ChainCallTests.paren_keeps_receiver
#print axioms JsProof.Flow.ChainCallTests.paren_guards
#print axioms JsProof.Flow.ChainCallTests.comma_discards
#print axioms JsProof.Flow.ChainCallTests.bare_function
#print axioms JsProof.Flow.ChainCallTests.replacement
#print axioms JsProof.Flow.ChainCallTests.getter_once
#print axioms JsProof.Flow.ChainCallTests.getter_chain
#print axioms JsProof.Flow.ChainCallTests.null_after_get
#print axioms JsProof.Flow.ChainCallTests.getter_throws
#print axioms JsProof.Flow.ChainCallTests.group_throws
#print axioms JsProof.Flow.ChainCallTests.invoke_throws
#print axioms JsProof.Flow.ChainCallTests.second_call
#print axioms JsProof.Flow.ChainCallTests.returns_null
#print axioms JsProof.Flow.ChainCallTests.construct_result
#print axioms JsProof.Flow.ChainCallTests.constructed_base
#print axioms JsProof.Flow.ChainCallTests.function_proxy
#print axioms JsProof.Flow.ChainCallTests.read_proxy
#print axioms JsProof.Flow.ChainCallTests.super_call
#print axioms JsProof.Flow.ChainCallTests.private_receiver
#print axioms JsProof.Flow.ChainCallTests.private_brand
#print axioms JsProof.Flow.ChainCallTests.private_read
