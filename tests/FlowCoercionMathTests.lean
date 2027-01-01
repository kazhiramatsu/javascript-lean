import FlowSpecs
import Test262Reflexivity

/-! Hint selection and numeric conversion order across user calls and error messages. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.CoercionMathTests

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

theorem mathcoerce_operand_order :
    observe "function go(){let s='';const a={valueOf(){s+='l';return 1}};const b={valueOf(){s+='r';return 2}};const get=()=>{s+='b';return b};return a+get()===3&&s==='blr'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_less_order :
    observe "function go(){let s='';const a={valueOf(){s+='l';return 3}};const b={valueOf(){s+='r';return 2}};return a>b&&a>=b&&s==='lrlr'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_addition_symbol :
    observe "function go(){let i=0;const a={valueOf(){i++;return 1}};try{Symbol.toStringTag+a}catch(e){return i===1&&e instanceof TypeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_multiplication_symbol :
    observe "function go(){let i=0;const a={valueOf(){i++;return 1}};try{Symbol.toStringTag*a}catch(e){return i===0&&e instanceof TypeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_order_symbol :
    observe "function go(){let i=0;const a={valueOf(){i++;return 1}};try{Symbol.hasInstance<a}catch(e){return i===1&&e instanceof TypeError}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_addition_throws :
    observe "function go(){let x=0;const a={valueOf(){throw 1}};const b={valueOf(){x++;return 1}};try{a+b}catch(e){return e===1&&x===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_rhs_before_hook :
    observe "function go(){let x=0;const a={valueOf(){x++;return 1}};const b=()=>{throw 2};try{a+b()}catch(e){return e===2&&x===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_rhs_changed :
    observe "function go(){const a={valueOf(){b.valueOf=()=>9;return 3}};const b={valueOf(){return 0}};return a*b===27}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_strict_uncoerced :
    observe "function go(){const a={[Symbol.toPrimitive](){throw 4}};return a===a&&a!==0&&!(!a)&&!!a&&void a===undefined&&(a||0)===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_concat :
    observe "function go(){const a={valueOf(){return 'age'}};const b={valueOf(){return 2n}};return a+b==='age2'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_mix :
    observe "function go(){const a={valueOf(){return 2n}};return a*3}" =
      .done (.error .typeError) := by kernel_rfl

theorem mathcoerce_text_numeric :
    observe "function go(){const a={valueOf(){return '11'}};return a-1===10&&a*2===22&&-a===-11}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_integer_division :
    observe "function go(){const a={valueOf(){return -11n}};return a/3n===-3n&&a%3n===-2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_divzero :
    observe "function go(){return 4n/({valueOf(){return 0n}})}" =
      .done (.error .rangeError) := by kernel_rfl

theorem mathcoerce_text_big :
    observe "function go(){const a={valueOf(){return '10'}};const b={valueOf(){return 11n}};return a<b&&b>=a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_text_order :
    observe "function go(){const a={valueOf(){return '10'}};const b={valueOf(){return '2'}};return a<b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_prefix :
    observe "function go(){let x={valueOf(){return 4n}};return ++x===5n&&x===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_postfix :
    observe "function go(){let x={valueOf(){return 4}};return x--===4&&x===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_numeric_update :
    observe "function go(){let x={valueOf(){return '7'}};return x++===7&&x===8}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_postfix_hint :
    observe "function go(){let h='';let x={[Symbol.toPrimitive](k){h+=k;return 8}};return x++===8&&h==='number'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_update_fault :
    observe "function go(){const old={valueOf(){throw 8}};let a=old;try{a++}catch(e){return e===8&&a===old}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_assignment_order :
    observe "function go(){let log='';const old={valueOf(){log+='c';return 1}};const a={get x(){log+='g';return old},set x(v){log+='s'}};const f=()=>{log+='r';return 2};a.x+=f();return log==='grcs'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_setter_not_called :
    observe "function go(){let i=0;const a={get x(){return 1},set x(v){i++}};try{a.x*=({valueOf(){throw 2}})}catch(e){return i===0&&e===2}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_no_truth_hook :
    observe "function go(){let n=0;const a={valueOf(){n++;return 0}};return (a&&true)&&n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_message_cause :
    observe "function go(){let log='';const a={toString(){log+='m';return 'text'}};const o={get cause(){log+='c';return 0}};const e=Error(a,o);return e.message==='text'&&e.cause===0&&log==='mc'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_cause_update :
    observe "function go(){const opts={};const a={toString(){opts.cause=this;return 5}};const e=TypeError(a,opts);return e.message==='5'&&e.cause===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_error_abrupt :
    observe "function go(){let i=0;const o={get cause(){i++;return 0}};try{Error({toString(){throw 'bad'}},o)}catch(e){return e==='bad'&&i===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_read_before_text :
    observe "function go(){const e=Error('before');e.name={toString(){e.message='after';return 'E'}};return e.toString()==='E: after'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_nested_error :
    observe "function go(){return Error(new RangeError('x')).message==='RangeError: x'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_proxy_key_method :
    observe "function go(){let n=0;const x={ [Symbol.toPrimitive]:new Proxy(function(){},{apply(t,r,a){n++;return r.value+a[0]}}),value:'x'};return x+1==='xdefault1'&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mathcoerce_proxy_revoked :
    observe "function go(){const f=Proxy.revocable(function(){return 2},{});const a={valueOf:f.proxy};f.revoke();return a+1}" =
      .done (.error .typeError) := by kernel_rfl

theorem mathcoerce_proxy_over_error :
    observe "function go(){const p=new Proxy(Error('x'),{});return p+''==='Error: x'}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.CoercionMathTests

#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_operand_order
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_less_order
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_addition_symbol
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_multiplication_symbol
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_order_symbol
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_addition_throws
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_rhs_before_hook
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_rhs_changed
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_strict_uncoerced
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_concat
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_mix
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_text_numeric
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_integer_division
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_divzero
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_text_big
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_text_order
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_prefix
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_postfix
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_numeric_update
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_postfix_hint
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_update_fault
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_assignment_order
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_setter_not_called
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_no_truth_hook
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_message_cause
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_cause_update
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_error_abrupt
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_read_before_text
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_nested_error
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_proxy_key_method
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_proxy_revoked
#print axioms JsProof.Flow.CoercionMathTests.mathcoerce_proxy_over_error
