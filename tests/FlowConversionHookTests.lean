import FlowSpecs
import Test262Reflexivity

/-! Lexical resolution and argument effects precede conversion. The four Number tests skip hooks. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ConversionHookTests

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

theorem cast_side_effect :
    observe "function go(){let s='';const x={valueOf(){s+='v';return 8}};return Number(x,s+='a',s+='b')===8&&s==='abv'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_throws_first :
    observe "function go(){let n=0;const x={valueOf(){n++;return 9}};const f=()=>{throw x};try{Number(x,f())}catch(e){return e===x&&n===0}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_bool_no_effect :
    observe "function go(){const a={get valueOf(){throw 7},[Symbol.toPrimitive](){throw 8}};return Boolean(a)&& !Number.isNaN(a)&& !Number.isSafeInteger(a)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_hint_number :
    observe "function go(){let s='';const x={[Symbol.toPrimitive](h){s=h;return 6n}};return Number(x)===6&&s==='number'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_hint_big :
    observe "function go(){let s='';const x={[Symbol.toPrimitive](h){s=h;return '17'}};return BigInt(x)===17n&&s==='number'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_hint_text :
    observe "function go(){let s='';const x={[Symbol.toPrimitive](h){s=h;return 1n}};return String(x)==='1'&&s==='string'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_hook_symbol :
    observe "function go(){return String({[Symbol.toPrimitive](){return Symbol.toStringTag}})}" =
      .done (.error .typeError) := by kernel_rfl

theorem cast_fallback_order :
    observe "function go(){const a={valueOf(){return 2},toString(){return '13'}};return String(a)==='13'&&BigInt(a)===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_syntax_write :
    observe "function go(){let n=0;const a={valueOf(){n++;return 'x'}};try{BigInt(a)}catch(e){return n===1&&e instanceof SyntaxError}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_throw_value :
    observe "function go(){let x=0;const e={};try{isNaN({get valueOf(){x++;throw e}})}catch(v){return e===v&&x===1}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_num_global :
    observe "function go(){let n=0;const x={valueOf(){n++;return '0'}};return !Number.isFinite(x)&&n===0&&isFinite(x)&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_extra_args :
    observe "function go(){let n=0;return Number.isInteger(7,n++)&&Boolean(true,n++)&&String(null,n++)==='null'&&n===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_str_tdz :
    observe "function go(){let n=0;try{String(n++);let String=0}catch(e){return n===0&&e instanceof ReferenceError}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_num_tdz :
    observe "function go(){let n=0;try{Number.isNaN(n++);let Number=0}catch(e){return n===0&&e instanceof ReferenceError}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_big_shadow :
    observe "function go(){const BigInt=x=>x+7;return BigInt(2)===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_num_shadow :
    observe "function go(){const Number=x=>x;return Number(12n)===12n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_captured :
    observe "function go(){let Number=x=>x+1;return Number(6,Number=x=>x-1)===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_method_shadow :
    observe "function go(){const Number={x:42,isSafeInteger(){return this.x}};return Number['isSafeInteger']()===42}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_callable_first :
    observe "function go(){let n=0;const Number={get isNaN(){n++;return x=>x}};return Number.isNaN(n++)===1&&n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_lookup_abrupt :
    observe "function go(){let n=0;const Number={get isFinite(){throw 5}};try{Number.isFinite(n++)}catch(e){return e===5&&n===0}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_local_noncallable :
    observe "function go(){let n=0;const Boolean=1;try{Boolean(n++)}catch(e){return e instanceof TypeError&&n===1}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_shadow_realm :
    observe "function go(){const String=function(){return this};return String()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_proxy_number :
    observe "function go(){let n=0;const a=new Proxy({valueOf(){return 3}},{get(t,k,r){n++;return Reflect.get(t,k,r)}});return Number(a)===3&&n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_revoked :
    observe "function go(){const r=Proxy.revocable({},{});r.revoke();return Boolean(r.proxy)&& !Number.isInteger(r.proxy)&& !Number.isFinite(r.proxy)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem cast_revoked_hook :
    observe "function go(){const r=Proxy.revocable({},{});r.revoke();return Number(r.proxy)}" =
      .done (.error .typeError) := by kernel_rfl

theorem cast_static_bracket :
    observe "function go(){return Object['is'](-0,0)===false&&Reflect['get']({x:42},'x')===42&&Array['isArray']([])}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ConversionHookTests

#print axioms JsProof.Flow.ConversionHookTests.cast_side_effect
#print axioms JsProof.Flow.ConversionHookTests.cast_throws_first
#print axioms JsProof.Flow.ConversionHookTests.cast_bool_no_effect
#print axioms JsProof.Flow.ConversionHookTests.cast_hint_number
#print axioms JsProof.Flow.ConversionHookTests.cast_hint_big
#print axioms JsProof.Flow.ConversionHookTests.cast_hint_text
#print axioms JsProof.Flow.ConversionHookTests.cast_hook_symbol
#print axioms JsProof.Flow.ConversionHookTests.cast_fallback_order
#print axioms JsProof.Flow.ConversionHookTests.cast_syntax_write
#print axioms JsProof.Flow.ConversionHookTests.cast_throw_value
#print axioms JsProof.Flow.ConversionHookTests.cast_num_global
#print axioms JsProof.Flow.ConversionHookTests.cast_extra_args
#print axioms JsProof.Flow.ConversionHookTests.cast_str_tdz
#print axioms JsProof.Flow.ConversionHookTests.cast_num_tdz
#print axioms JsProof.Flow.ConversionHookTests.cast_big_shadow
#print axioms JsProof.Flow.ConversionHookTests.cast_num_shadow
#print axioms JsProof.Flow.ConversionHookTests.cast_captured
#print axioms JsProof.Flow.ConversionHookTests.cast_method_shadow
#print axioms JsProof.Flow.ConversionHookTests.cast_callable_first
#print axioms JsProof.Flow.ConversionHookTests.cast_lookup_abrupt
#print axioms JsProof.Flow.ConversionHookTests.cast_local_noncallable
#print axioms JsProof.Flow.ConversionHookTests.cast_shadow_realm
#print axioms JsProof.Flow.ConversionHookTests.cast_proxy_number
#print axioms JsProof.Flow.ConversionHookTests.cast_revoked
#print axioms JsProof.Flow.ConversionHookTests.cast_revoked_hook
#print axioms JsProof.Flow.ConversionHookTests.cast_static_bracket
