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

theorem proto_literal :
    observe "function go(){let p={n:1n};let o={__proto__:p,['__proto__']:5n};return o.n+o.__proto__}" =
      .done (.ok (big 6)) := by kernel_rfl

theorem proto_ignored :
    observe "function go(){let n=2n;let o={n,__proto__:1n};return o.n===2n && o.__proto__!==1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_null :
    observe "function go(){let o={__proto__:null};o.__proto__=5n;return o.__proto__}" =
      .done (.ok (big 5)) := by kernel_rfl

theorem key_once :
    observe "function key(o){o.calls++;return 'x'}function go(){let o={calls:0n,x:3n};let old=o[key(o)]++;return o.calls*100n+old*10n+o.x}" =
      .done (.ok (big 134)) := by kernel_rfl

theorem computed_order :
    observe "function go(){let i=0n;let o={[i++]:i++,[i++]:i++};return o[0]*10n+o[2]}" =
      .done (.ok (big 13)) := by kernel_rfl

theorem compound_order :
    observe "function go(){let i=1n;i+=(i=4n);return i}" =
      .done (.ok (big 5)) := by kernel_rfl

theorem throwing_lhs :
    observe "function go(){let i=0n;try{null[i++] += i++}catch{}return i}" =
      .done (.ok (big 1)) := by kernel_rfl

theorem logical_skip :
    observe "function go(){const x=42n;const y=null;let n=0n;x||=n++;x??=n++;y&&=n++;return n}" =
      .done (.ok (big 0)) := by kernel_rfl

theorem logical_take :
    observe "function go(){let x=null;x??=5n;x&&=x*2n;return x}" =
      .done (.ok (big 10)) := by kernel_rfl

theorem converted_old :
    observe "function go(){let x='12';let y=x++;return y===12 && x===13}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem string_index :
    observe "function go(){return '😀'.length===2 && '😀'[0]==='\\uD83D' && '😀'[1]==='\\uDE00'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem string_readonly :
    observe "function go(){'abc'[0]='z'}" =
      .done (.error .typeError) := by kernel_rfl

theorem comparison :
    observe "function go(){return 6n<'0x10' && '0.5'<=1 && !(2n>'1.5') && !('1.5'>=2n)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem for_update :
    observe "function go(){let k=0n;for(let i=0n;i<4n;i++){if(i===2n){continue}k+=i}return k}" =
      .done (.ok (big 4)) := by kernel_rfl

theorem const_update :
    observe "function go(){const k=0n;return k++}" =
      .done (.error .typeError) := by kernel_rfl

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
#print axioms JsProof.Flow.ExecutionTests.proto_literal
#print axioms JsProof.Flow.ExecutionTests.proto_ignored
#print axioms JsProof.Flow.ExecutionTests.proto_null
#print axioms JsProof.Flow.ExecutionTests.key_once
#print axioms JsProof.Flow.ExecutionTests.computed_order
#print axioms JsProof.Flow.ExecutionTests.compound_order
#print axioms JsProof.Flow.ExecutionTests.throwing_lhs
#print axioms JsProof.Flow.ExecutionTests.logical_skip
#print axioms JsProof.Flow.ExecutionTests.logical_take
#print axioms JsProof.Flow.ExecutionTests.converted_old
#print axioms JsProof.Flow.ExecutionTests.string_index
#print axioms JsProof.Flow.ExecutionTests.string_readonly
#print axioms JsProof.Flow.ExecutionTests.comparison
#print axioms JsProof.Flow.ExecutionTests.for_update
#print axioms JsProof.Flow.ExecutionTests.const_update
