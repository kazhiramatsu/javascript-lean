import FlowSpecs
import Test262Reflexivity

/-! Power assignment through getters, coercions, throws, proxies, super and private fields. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PowerEffectsTests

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

theorem pow_get_set :
    observe "function go(){let log=0n;let o={get x(){log=1n;return 3n},set x(v){log=log*10n+v}};let r=(o.x **= (log=2n));return log===29n && r===9n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_read_order :
    observe "function go(){let n=0n;let o={get x(){n=n*10n+1n;return {valueOf(){n=n*10n+3n;return 2n}}},set x(v){n=n*10n+5n}};let rhs=()=>{n=n*10n+2n;return {valueOf(){n=n*10n+4n;return 3n}}};let v=(o.x **= rhs());return v===8n && n===12345n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_get_abrupt :
    observe "function go(){let n=0n;let o={get x(){n=1n;throw 7n},set x(v){n=3n}};try{o.x **= (n=2n)}catch(e){return n===1n && e===7n}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_set_abrupt :
    observe "function go(){let n=0n;let o={get x(){n=1n;return 3n},set x(v){n=v;throw 7n}};try{o.x **= 2n}catch(e){return n===9n && e===7n}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_negative_set :
    observe "function go(){let n=0n;let o={get x(){n=1n;return 3n},set x(v){n=9n}};try{o.x **= -1n}catch(e){return n===1n && e instanceof RangeError}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_type_set :
    observe "function go(){let n=0n;let o={get x(){n=1n;return 3n},set x(v){n=9n}};try{o.x **= 1}catch(e){return n===1n && e instanceof TypeError}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_left_coerce :
    observe "function go(){let n=0n;let a={valueOf(){n=1n;throw 4n}};let b={valueOf(){n=2n;return 3n}};try{return a ** b}catch(e){return n===1n && e===4n}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_right_eval :
    observe "function go(){let n=0n;let a={valueOf(){n=1n;return 3n}};let f=()=>{n=2n;throw 4n};try{return a ** f()}catch(e){return n===2n && e===4n}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_symbol_left :
    observe "function go(){let n=0n;let a=Symbol.toPrimitive;let b={valueOf(){n=2n;return 3n}};try{return a ** b}catch(e){return n===0n && e instanceof TypeError}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_rhs_gets :
    observe "function go(){let n=0n;let o={get a(){n=1n;return 3n},get b(){n=n*10n+2n;return 2n}};return o.a ** o.b === 9n && n===12n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_indirect :
    observe "function go(){let n=0n;let o={x:3n};let f=()=>{n++;return o};let result=(f().x **= 2n);return n===1n && result===9n && o.x===9n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_proxy :
    observe "function go(){let n=0n;let o={x:3n};let p=new Proxy(o,{get(t,k,r){n=1n;return t[k]},set(t,k,v,r){n=n*10n+2n;t[k]=v;return true}});p.x **= 3n;return o.x===27n && n===12n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_private_field :
    observe "function go(){class C{#x=2n;f(){this.#x **= 4n;return this.#x}}return new C().f()===16n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_super :
    observe "function go(){class A{get x(){return this.y}set x(v){this.y=v}}class B extends A{f(){this.y=3n;super.x **= 2n;return this.y}}return new B().f()===9n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_missing_property :
    observe "function go(){let o={}; o.x **= 2n;}" =
      .done (.error .typeError) := by kernel_rfl

theorem pow_const :
    observe "function go(){const x=3n; x **= 2n;}" =
      .done (.error .typeError) := by kernel_rfl

theorem pow_delete :
    observe "function go(){let o={x:3n};return (o.x **= (delete o.x,2n))===9n && o.x===9n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_computed :
    observe "function go(){let ob={x:2n};let i=0;let k=()=>{i++;return 'x'};return (ob[k()] **= 4n)===16n && i===1 && ob.x===16n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pow_tdz :
    observe "function go(){n **= 2n; let n=0n;}" =
      .done (.error .referenceError) := by kernel_rfl

end JsProof.Flow.PowerEffectsTests

#print axioms JsProof.Flow.PowerEffectsTests.pow_get_set
#print axioms JsProof.Flow.PowerEffectsTests.pow_read_order
#print axioms JsProof.Flow.PowerEffectsTests.pow_get_abrupt
#print axioms JsProof.Flow.PowerEffectsTests.pow_set_abrupt
#print axioms JsProof.Flow.PowerEffectsTests.pow_negative_set
#print axioms JsProof.Flow.PowerEffectsTests.pow_type_set
#print axioms JsProof.Flow.PowerEffectsTests.pow_left_coerce
#print axioms JsProof.Flow.PowerEffectsTests.pow_right_eval
#print axioms JsProof.Flow.PowerEffectsTests.pow_symbol_left
#print axioms JsProof.Flow.PowerEffectsTests.pow_rhs_gets
#print axioms JsProof.Flow.PowerEffectsTests.pow_indirect
#print axioms JsProof.Flow.PowerEffectsTests.pow_proxy
#print axioms JsProof.Flow.PowerEffectsTests.pow_private_field
#print axioms JsProof.Flow.PowerEffectsTests.pow_super
#print axioms JsProof.Flow.PowerEffectsTests.pow_missing_property
#print axioms JsProof.Flow.PowerEffectsTests.pow_const
#print axioms JsProof.Flow.PowerEffectsTests.pow_delete
#print axioms JsProof.Flow.PowerEffectsTests.pow_computed
#print axioms JsProof.Flow.PowerEffectsTests.pow_tdz
