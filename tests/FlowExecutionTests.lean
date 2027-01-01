import FlowSpecs
import Test262Reflexivity

/-! Closed source-to-execution controls. In particular a missing derivation,
an incomplete search and an abrupt JavaScript completion are distinct. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ExecutionTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 96 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem higher_test :
    observe "function apply(f,v){return f(v);} function inc(x){return x+1n;} export function go(){return apply(inc,9n)}" =
      .done (.ok (big 10)) := by kernel_rfl

theorem finally_test :
    observe "function go(){let box={x:0n};try{throw true} catch(e){box.x=1n} finally{box.x=box.x+1n}return box.x}" =
      .done (.ok (big 2)) := by kernel_rfl

theorem order_test :
    observe "function go(){let n=0n;try{null[n=n+1n]=n=n+10n} catch{}return n}" =
      .done (.ok (big 11)) := by kernel_rfl

theorem cyclic_test :
    observe "function go(){let o={};try{o.__proto__=o} catch{return true}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_test :
    observe "function go(){let a={x:5n};let b={};b.__proto__=a;let x=b.x;b.x=10n;return x+a.x+b.x}" =
      .done (.ok (big 20)) := by kernel_rfl

theorem method_test :
    observe "function get(){return this.field}function go(){let b={field:7n,f:get};return b.f()}" =
      .done (.ok (big 7)) := by kernel_rfl

theorem guard_test :
    observe "function f(x){return typeof x === 'bigint' && x!==0n ? 10n/x:0n}function go(){return f(true)+f(0n)+f(5n)}" =
      .done (.ok (big 2)) := by kernel_rfl

theorem loop_test :
    observe "function go(){let n=0n;while(n<4n){n=n+1n;if(n===2n){continue}if(n===3n){break}}return n}" =
      .done (.ok (big 3)) := by kernel_rfl

theorem err_test :
    observe "function go(){try{throw true}finally{throw false}}" =
      .done (.error (.throwValue (flag false))) := by kernel_rfl

theorem diverge_test :
    observe "function go(){while(true){}}" =
      .exhausted := by kernel_rfl

theorem readonly_test :
    observe "function go(){const x=1n; x=2n}" =
      .done (.error .typeError) := by kernel_rfl

theorem null_lhs :
    observe "function go(){let k=0n; try {null[k=k+1n] = k=k+3n;}catch{} return k;}" =
      .done (.ok (big 4)) := by kernel_rfl

theorem receiver_loss :
    observe "function f(){return this}function go(){let r={f:f};return (true?r.f:r.f)()}" =
      .done (.ok .undef) := by kernel_rfl

theorem catch_binding :
    observe "function go(){let x=3n;try{throw 9n}catch(x){x=x+4n}return x}" =
      .done (.ok (big 3)) := by kernel_rfl

theorem finally_return :
    observe "function go(){try{return 4n}finally{return 6n}}" =
      .done (.ok (big 6)) := by kernel_rfl

theorem arguments_before_throw :
    observe "function go(){let x=0n;try{false(x=7n)}catch{}return x}" =
      .done (.ok (big 7)) := by kernel_rfl

theorem record_order :
    observe "function go(){let x={a:1n};x['a']=x.a+1n;return x.a}" =
      .done (.ok (big 2)) := by kernel_rfl

theorem no_wrapper :
    observe "function go(){return (true).x}" =
      .blocked "primitive wrapper" := by kernel_rfl

end JsProof.Flow.ExecutionTests

#print axioms JsProof.Flow.ExecutionTests.higher_test
#print axioms JsProof.Flow.ExecutionTests.finally_test
#print axioms JsProof.Flow.ExecutionTests.order_test
#print axioms JsProof.Flow.ExecutionTests.cyclic_test
#print axioms JsProof.Flow.ExecutionTests.proto_test
#print axioms JsProof.Flow.ExecutionTests.method_test
#print axioms JsProof.Flow.ExecutionTests.guard_test
#print axioms JsProof.Flow.ExecutionTests.loop_test
#print axioms JsProof.Flow.ExecutionTests.err_test
#print axioms JsProof.Flow.ExecutionTests.diverge_test
#print axioms JsProof.Flow.ExecutionTests.readonly_test
#print axioms JsProof.Flow.ExecutionTests.null_lhs
#print axioms JsProof.Flow.ExecutionTests.receiver_loss
#print axioms JsProof.Flow.ExecutionTests.catch_binding
#print axioms JsProof.Flow.ExecutionTests.finally_return
#print axioms JsProof.Flow.ExecutionTests.arguments_before_throw
#print axioms JsProof.Flow.ExecutionTests.record_order
#print axioms JsProof.Flow.ExecutionTests.no_wrapper
