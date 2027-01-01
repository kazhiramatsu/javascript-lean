import FlowSpecs
import Test262Reflexivity

/-! Local bindings, temporal dead zones and effects of read-only property writes. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.GlobalShadowTests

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

theorem shadow_nan :
    observe "function go(){let NaN=33;NaN++;return NaN===34&&Number.isNaN(Number.NaN)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_infinity :
    observe "function go(){let Infinity=9;Infinity*=2;return Infinity===18&&Number.POSITIVE_INFINITY===1/0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_undefined :
    observe "function go(){let undefined=3;undefined++;return undefined===4&&void 0!==undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_shorthand :
    observe "function go(){const undefined=8;const NaN='n';const o={undefined,NaN};return o.undefined===8&&o.NaN==='n'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_params :
    observe "function go(){const f=(undefined,NaN,Infinity)=>undefined+NaN+Infinity;return f(1,2,3)===6}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_captured :
    observe "function go(){let Infinity=1;const f=()=>Infinity;Infinity=3;return f()===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_closure_write :
    observe "function go(){let undefined=1;const f=()=>undefined=2;return f()===2&&undefined===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_catch :
    observe "function go(){try{throw 42}catch(undefined){return undefined===42}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_early :
    observe "function go(){{return undefined;let undefined=2}}" =
      .done (.error .referenceError) := by kernel_rfl

theorem shadow_early_typeof :
    observe "function go(){return typeof NaN;let NaN=1}" =
      .done (.error .referenceError) := by kernel_rfl

theorem shadow_early_capture :
    observe "function go(){const f=()=>Infinity;return f();let Infinity=0}" =
      .done (.error .referenceError) := by kernel_rfl

theorem shadow_number :
    observe "function go(){const Number={MAX_VALUE:5};Number.MAX_VALUE=8;return Number.MAX_VALUE===8}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_math :
    observe "function go(){const Math={PI:4};return delete Math.PI&&!('PI' in Math)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_math_early :
    observe "function go(){return Math.PI;const Math={}}" =
      .done (.error .referenceError) := by kernel_rfl

theorem shadow_number_early :
    observe "function go(){return Number.MAX_SAFE_INTEGER;let Number}" =
      .done (.error .referenceError) := by kernel_rfl

theorem shadow_math_accessor :
    observe "function go(){let s='';const Math={get PI(){s+='g';return this.a},set PI(x){s+='s';this.a=x},a:7};Math.PI++;return s==='gs'&&Math.a===8}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_method_receiver :
    observe "function go(){const Number={MAX_VALUE(){return this}};return Number.MAX_VALUE()===Number}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_symbol :
    observe "function go(){const Symbol={toPrimitive:3};return Symbol.toPrimitive===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_rhs_order :
    observe "function go(){let n=0;try{Infinity=n++}catch(e){return n===1&&Infinity===1/0&&e instanceof TypeError}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_rhs_throw :
    observe "function go(){let n=0;const f=()=>{n++;throw 8};try{Number.NaN=f()}catch(e){return e===8&&n===1}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_rhs_tdz :
    observe "function go(){let n=0;try{undefined=n++;let undefined}catch(e){return e instanceof ReferenceError&&n===1}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_property_tdz :
    observe "function go(){let n=0;try{Math.PI=n++;let Math}catch(e){return e instanceof ReferenceError&&n===0}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_immutable_early :
    observe "function go(){let n=0;try{undefined??=n++}catch(e){return n===1&&e instanceof TypeError}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_update_trap :
    observe "function go(){let n=0;const Math=new Proxy({PI:1},{get(t,k){n++;return t[k]},set(t,k,v){t[k]=v;n++;return true}});return ++Math.PI===2&&n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_bracket :
    observe "function go(){const Number={EPSILON:1};return ++Number['EPSILON']===2&&Number.EPSILON===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_alias :
    observe "function go(){let Number={NaN:2};const o=Number;Number.NaN=(Number={},3);return o.NaN===3&&Number.NaN===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.GlobalShadowTests

#print axioms JsProof.Flow.GlobalShadowTests.shadow_nan
#print axioms JsProof.Flow.GlobalShadowTests.shadow_infinity
#print axioms JsProof.Flow.GlobalShadowTests.shadow_undefined
#print axioms JsProof.Flow.GlobalShadowTests.shadow_shorthand
#print axioms JsProof.Flow.GlobalShadowTests.shadow_params
#print axioms JsProof.Flow.GlobalShadowTests.shadow_captured
#print axioms JsProof.Flow.GlobalShadowTests.shadow_closure_write
#print axioms JsProof.Flow.GlobalShadowTests.shadow_catch
#print axioms JsProof.Flow.GlobalShadowTests.shadow_early
#print axioms JsProof.Flow.GlobalShadowTests.shadow_early_typeof
#print axioms JsProof.Flow.GlobalShadowTests.shadow_early_capture
#print axioms JsProof.Flow.GlobalShadowTests.shadow_number
#print axioms JsProof.Flow.GlobalShadowTests.shadow_math
#print axioms JsProof.Flow.GlobalShadowTests.shadow_math_early
#print axioms JsProof.Flow.GlobalShadowTests.shadow_number_early
#print axioms JsProof.Flow.GlobalShadowTests.shadow_math_accessor
#print axioms JsProof.Flow.GlobalShadowTests.shadow_method_receiver
#print axioms JsProof.Flow.GlobalShadowTests.shadow_symbol
#print axioms JsProof.Flow.GlobalShadowTests.shadow_rhs_order
#print axioms JsProof.Flow.GlobalShadowTests.shadow_rhs_throw
#print axioms JsProof.Flow.GlobalShadowTests.shadow_rhs_tdz
#print axioms JsProof.Flow.GlobalShadowTests.shadow_property_tdz
#print axioms JsProof.Flow.GlobalShadowTests.shadow_immutable_early
#print axioms JsProof.Flow.GlobalShadowTests.shadow_update_trap
#print axioms JsProof.Flow.GlobalShadowTests.shadow_bracket
#print axioms JsProof.Flow.GlobalShadowTests.shadow_alias
