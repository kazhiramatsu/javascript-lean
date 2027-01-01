import FlowSpecs
import Test262Reflexivity

/-! Unary plus applies ToNumber after exactly one operand evaluation. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PlusTests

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

theorem plus_zero :
    observe "function go(){return Object.is(+-0,-0)&&Object.is(+0,0)&&Object.is(+'-0',-0)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem plus_bool_null :
    observe "function go(){return +true===1&&+false===0&&+null===0&&Object.is(+undefined,0/0)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem plus_strings :
    observe "function go(){return +'0x10'===16&&+' 3.5 '===3.5&&+''===0&&+'1E-2'===0.01}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem plus_not_numeric :
    observe "function go(){return Object.is(+'NaN',0/0)&&Object.is(+'1_000',0/0)&&Object.is(+'1n',0/0)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem plus_big :
    observe "function go(){return +2n}" =
      .done (.error .typeError) := by kernel_rfl

theorem plus_symbol :
    observe "function go(){return +Symbol.toStringTag}" =
      .done (.error .typeError) := by kernel_rfl

theorem plus_hint :
    observe "function go(){const a={[Symbol.toPrimitive](h){return h==='number'?'12.75':'0'}};return +a===12.75}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem plus_object_big :
    observe "function go(){const a={[Symbol.toPrimitive](){return 2n}};return +a}" =
      .done (.error .typeError) := by kernel_rfl

theorem plus_object_symbol :
    observe "function go(){return +{valueOf(){return Symbol.hasInstance}}}" =
      .done (.error .typeError) := by kernel_rfl

theorem plus_no_primitive :
    observe "function go(){return +{valueOf(){return {}},toString(){return {}}}}" =
      .done (.error .typeError) := by kernel_rfl

theorem plus_ordinary :
    observe "function go(){let n=0;const a={valueOf(){n=n*10+1;return this},toString(){n=n*10+2;return '4'}};return +a===4&&n===12}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem plus_abrupt :
    observe "function go(){let n=0;const q={};try{+{get valueOf(){n++;throw q},toString(){n++;return '2'}}}catch(x){return n===1&&x===q}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem plus_proxy :
    observe "function go(){let n=0;const p=new Proxy({},{get(t,k,r){n++;return h=>h==='number'&&r===p?1:2}});return +p===1&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem plus_order :
    observe "function go(){let n=0;const a={valueOf(){n=2;return 4}};return +a+n===6}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem plus_precedence :
    observe "function go(){let x=3;return +x++===3&&x===4&&+ +'-2'===-2&&+(.5*6)===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem plus_negation :
    observe "function go(){return +!-0===1&&-(+'-1.5')===1.5&&- -2n===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem plus_invalid_new :
    observe "function go(){return new +1}" =
      .parsedError := by kernel_rfl

theorem plus_invalid_target :
    observe "function go(){let x=1;(+x)++}" =
      .parsedError := by kernel_rfl

theorem plus_invalid_class :
    observe "function go(){class C extends +1{}return C}" =
      .parsedError := by kernel_rfl

end JsProof.Flow.PlusTests

#print axioms JsProof.Flow.PlusTests.plus_zero
#print axioms JsProof.Flow.PlusTests.plus_bool_null
#print axioms JsProof.Flow.PlusTests.plus_strings
#print axioms JsProof.Flow.PlusTests.plus_not_numeric
#print axioms JsProof.Flow.PlusTests.plus_big
#print axioms JsProof.Flow.PlusTests.plus_symbol
#print axioms JsProof.Flow.PlusTests.plus_hint
#print axioms JsProof.Flow.PlusTests.plus_object_big
#print axioms JsProof.Flow.PlusTests.plus_object_symbol
#print axioms JsProof.Flow.PlusTests.plus_no_primitive
#print axioms JsProof.Flow.PlusTests.plus_ordinary
#print axioms JsProof.Flow.PlusTests.plus_abrupt
#print axioms JsProof.Flow.PlusTests.plus_proxy
#print axioms JsProof.Flow.PlusTests.plus_order
#print axioms JsProof.Flow.PlusTests.plus_precedence
#print axioms JsProof.Flow.PlusTests.plus_negation
#print axioms JsProof.Flow.PlusTests.plus_invalid_new
#print axioms JsProof.Flow.PlusTests.plus_invalid_target
#print axioms JsProof.Flow.PlusTests.plus_invalid_class
