import FlowSpecs
import Test262Reflexivity

/-! Bitwise expression and assignment order, exceptions and receiver identity. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.BitEffectsTests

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

theorem bit_conversion_order :
    observe "function go(){let log=0;let a=()=>{log=log*10+1;return {valueOf(){log=log*10+3;return 3}}};let b=()=>{log=log*10+2;return {valueOf(){log=log*10+4;return 4}}};return (a()|b())===7 && log===1234;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_hint :
    observe "function go(){let n=0;let o={[Symbol.toPrimitive](h){n=h==='number'?1:2;return 6n}};return ~o===-7n && n===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_text_hook :
    observe "function go(){let n=0;let o={valueOf(){n++;return {}},toString(){n++;return '4294967295'}};return ~o===0 && n===2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_unary_abrupt :
    observe "function go(){let n=0;let o={get valueOf(){n=2;throw 9n}};try{~o}catch(e){return e===9n && n===2}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_skips_rhs_hook :
    observe "function go(){let n=0;let a={valueOf(){n++;return Symbol.toPrimitive}};let b={valueOf(){n+=2;return 3}};try{a ^ b}catch(e){return n===1 && e instanceof TypeError}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_rhs_abrupt :
    observe "function go(){let n=0;let a={valueOf(){n+=1;return 5n}};let fail=()=>{n+=2;throw 3n};try{a<<fail()}catch(e){return n===2 && e===3n}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_get_set :
    observe "function go(){let log=0;let o={get x(){log=1;return 10},set x(v){log=log*10+v}};let r=(o.x&=(log=3));return log===32 && r===2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_no_set :
    observe "function go(){let log=0;let o={get x(){log=1;return 9n},set x(v){log=4}};try{o.x>>>= (log=2, 1n)}catch(e){return log===2 && e instanceof TypeError}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_failed_mix :
    observe "function go(){let log=0;let o={get x(){log=1;return {valueOf(){log=log*10+3;return 9n}}},set x(v){log=5}};try{o.x ^= (log=2,{valueOf(){log=log*10+4;return 3}})}catch(e){return log===234 && e instanceof TypeError}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_bad_rhs :
    observe "function go(){let n=0;let o={get x(){n=1;throw 6n},set x(v){n=4}};try{o.x >>= (n=2)}catch(e){return n===1 && e===6n}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_setter_abrupt :
    observe "function go(){let n=0;let o={get x(){return -2},set x(v){n=v;throw 7n}};try{o.x >>>= 1}catch(e){return n===2147483647 && e===7n}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_computed :
    observe "function go(){let n=0;let o={x:6n};let f=()=>{n++;return 'x'};let z=(o[f()] &= 5n);return n===1 && z===4n && o.x===4n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_proxy :
    observe "function go(){let n=0;let o={x:1};let p=new Proxy(o,{get(t,k,r){n++;return t[k]},set(t,k,v,r){n+=2;t[k]=v;return true}});return (p.x <<= 2)===4 && n===3 && o.x===4;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_private :
    observe "function go(){class C{#x=-1n; flip(n){return this.#x^=n}}let c=new C();return c.flip(5n)===-6n && c.flip(5n)===-1n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_super :
    observe "function go(){class A{get data(){return this.v}set data(v){this.v=v}}class B extends A{go(){this.v=9n;return super.data>>=1n}}let b=new B();return b.go()===4n && b.v===4n;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_assignment_guard :
    observe "function go(){const x=2n;try{x|=4n}catch(e){return e instanceof TypeError && x===2n}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_type_before_shift :
    observe "function go(){let n=0;let a={valueOf(){n++;return 7n}};let b={valueOf(){n++;return 4n}};try{a >>> b}catch(e){return n===2 && e instanceof TypeError}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bit_stop_order :
    observe "function go(){let n=0;let a={valueOf(){n++;throw 3n}};let b={valueOf(){n+=3;return 2n}};try{a & b}catch(e){return n===1 && e===3n}return false;}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.BitEffectsTests

#print axioms JsProof.Flow.BitEffectsTests.bit_conversion_order
#print axioms JsProof.Flow.BitEffectsTests.bit_hint
#print axioms JsProof.Flow.BitEffectsTests.bit_text_hook
#print axioms JsProof.Flow.BitEffectsTests.bit_unary_abrupt
#print axioms JsProof.Flow.BitEffectsTests.bit_skips_rhs_hook
#print axioms JsProof.Flow.BitEffectsTests.bit_rhs_abrupt
#print axioms JsProof.Flow.BitEffectsTests.bit_get_set
#print axioms JsProof.Flow.BitEffectsTests.bit_no_set
#print axioms JsProof.Flow.BitEffectsTests.bit_failed_mix
#print axioms JsProof.Flow.BitEffectsTests.bit_bad_rhs
#print axioms JsProof.Flow.BitEffectsTests.bit_setter_abrupt
#print axioms JsProof.Flow.BitEffectsTests.bit_computed
#print axioms JsProof.Flow.BitEffectsTests.bit_proxy
#print axioms JsProof.Flow.BitEffectsTests.bit_private
#print axioms JsProof.Flow.BitEffectsTests.bit_super
#print axioms JsProof.Flow.BitEffectsTests.bit_assignment_guard
#print axioms JsProof.Flow.BitEffectsTests.bit_type_before_shift
#print axioms JsProof.Flow.BitEffectsTests.bit_stop_order
