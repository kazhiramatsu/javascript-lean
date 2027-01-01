import FlowSpecs
import Test262Reflexivity

/-! At most one object is converted with the default hint. Abrupt results retain earlier writes. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.EqualityHookTests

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

theorem equality_default :
    observe "function go(){let n=0;const a={[Symbol.toPrimitive](h){n++;return h}};return a=='default'&&'default'==a&&n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_once :
    observe "function go(){let n=0;const a={valueOf(){return ++n}};return a==1&&n===1&&2n==a&&n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_boolean :
    observe "function go(){const a={valueOf(){return '1'}};return true==a&&a==true&&a!=false&&false!=a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_rhs_before :
    observe "function go(){let i=0;const a={valueOf(){return i}};return a==(i=3)&&i===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_replace :
    observe "function go(){const a={valueOf(){return 9}};const f=()=>{a.valueOf=()=>4;return 4};return a==f()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_right_hook :
    observe "function go(){let n=0;const a={valueOf(){return ++n}};return (n=2)!=a&&n===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_reversed :
    observe "function go(){let n='';const a={valueOf(){n+='v';return this},toString(){n+='s';return '12'}};return 12n==a&&n==='vs'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_hook_boolean :
    observe "function go(){const x={[Symbol.toPrimitive](){return false}};return x==''&&x==0n&&x=='0'&&!(x=='false')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_hook_null :
    observe "function go(){const x={valueOf(){return null}};return x!=null&&x!=undefined&&x!=false&&x!=''&&x!=0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_hook_symbol :
    observe "function go(){const k=Symbol.hasInstance;const a={[Symbol.toPrimitive](){return k}};return a==k&&k==a&&a!='x'&&0n!=a&&a!=false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_null_method :
    observe "function go(){const x={[Symbol.toPrimitive]:null,valueOf(){return 8}};return x==8}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_ordinary :
    observe "function go(){return {}=='[object Object]'&&'[object Object]'=={}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_numeric :
    observe "function go(){return {valueOf(){return '02'}}==2&&'2'!={valueOf(){return '02'}}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_big :
    observe "function go(){return {valueOf(){return 9007199254740993n}}!=9007199254740993&&'9007199254740993'=={valueOf(){return 9007199254740993n}}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_class :
    observe "function go(){class A{constructor(){this.x=10}valueOf(){return this.x++}}const a=new A;return a==10n&&11==a&&a.x===12}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_proxy :
    observe "function go(){let n=0;const p=new Proxy({},{get(t,k,r){n++;return h=>r===p&&k===Symbol.toPrimitive&&h==='default'?42:0}});return 42==p&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_no_hook :
    observe "function go(){return Object.create(null)==0}" =
      .done (.error .typeError) := by kernel_rfl

theorem equality_bad_hook :
    observe "function go(){return 0!={[Symbol.toPrimitive]:true}}" =
      .done (.error .typeError) := by kernel_rfl

theorem equality_bad_result :
    observe "function go(){return {[Symbol.toPrimitive](){return this},valueOf(){return 1}}==1}" =
      .done (.error .typeError) := by kernel_rfl

theorem equality_both_fail :
    observe "function go(){return ''=={toString(){return this},valueOf(){return this}}}" =
      .done (.error .typeError) := by kernel_rfl

theorem equality_throw_value :
    observe "function go(){let n=0;const t={};const a={valueOf(){n++;throw t},toString(){n+=4;return 'x'}};try{return a!=0}catch(e){return e===t&&n===1}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_throw_get :
    observe "function go(){const q={};let after=false;const a={get [Symbol.toPrimitive](){after=true;throw q}};try{return true==a}catch(e){return after&&e===q}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_skip_rhs :
    observe "function go(){let n=0;const f=()=>{throw 3};try{return f()==++n}catch(e){return e===3&&n===0}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem equality_skip_hook :
    observe "function go(){let n=0;const a={valueOf(){return ++n}};const f=()=>{throw 8};try{return a!=f()}catch(e){return e===8&&n===0}}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.EqualityHookTests

#print axioms JsProof.Flow.EqualityHookTests.equality_default
#print axioms JsProof.Flow.EqualityHookTests.equality_once
#print axioms JsProof.Flow.EqualityHookTests.equality_boolean
#print axioms JsProof.Flow.EqualityHookTests.equality_rhs_before
#print axioms JsProof.Flow.EqualityHookTests.equality_replace
#print axioms JsProof.Flow.EqualityHookTests.equality_right_hook
#print axioms JsProof.Flow.EqualityHookTests.equality_reversed
#print axioms JsProof.Flow.EqualityHookTests.equality_hook_boolean
#print axioms JsProof.Flow.EqualityHookTests.equality_hook_null
#print axioms JsProof.Flow.EqualityHookTests.equality_hook_symbol
#print axioms JsProof.Flow.EqualityHookTests.equality_null_method
#print axioms JsProof.Flow.EqualityHookTests.equality_ordinary
#print axioms JsProof.Flow.EqualityHookTests.equality_numeric
#print axioms JsProof.Flow.EqualityHookTests.equality_big
#print axioms JsProof.Flow.EqualityHookTests.equality_class
#print axioms JsProof.Flow.EqualityHookTests.equality_proxy
#print axioms JsProof.Flow.EqualityHookTests.equality_no_hook
#print axioms JsProof.Flow.EqualityHookTests.equality_bad_hook
#print axioms JsProof.Flow.EqualityHookTests.equality_bad_result
#print axioms JsProof.Flow.EqualityHookTests.equality_both_fail
#print axioms JsProof.Flow.EqualityHookTests.equality_throw_value
#print axioms JsProof.Flow.EqualityHookTests.equality_throw_get
#print axioms JsProof.Flow.EqualityHookTests.equality_skip_rhs
#print axioms JsProof.Flow.EqualityHookTests.equality_skip_hook
