import FlowSpecs
import Test262Reflexivity

/-! Lexical super, live prototypes, separate receivers, updates and deletion. -/
set_option maxHeartbeats 52000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.SuperTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 1280 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem plain_data :
    observe "function go(){const a={__proto__:{x:1n},x:2n,f(){return super.x}};return a.f()===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem computed :
    observe "function go(){const a={__proto__:{x:1n},f(k){return super[k]}};return a.f('x')===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem numeric_key :
    observe "function go(){const a={__proto__:{2:'two'},f(k){return super[k]}};return a.f(2n)==='two'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem ancestor :
    observe "function go(){const a={__proto__:{__proto__:{x:3}},f(){return super.x}};return a.f()===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem missing :
    observe "function go(){const a={f(){return super.missing}};return a.f()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method :
    observe "function go(){const a={__proto__:{g(){return this}},f(){return super.g()}};return a.f()===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nested_method :
    observe "function go(){const a={__proto__:{__proto__:{g(){return this}},h(){return super.g()}},f(){return super.h()}};return a.f()===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem transfer_home :
    observe "function go(){const a={__proto__:{x:3},f(){return super.x+this.x}};const b={__proto__:{x:8},x:4,f:a.f};return b.f()===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem copy_home :
    observe "function go(){const a={__proto__:{x:3},f(){return super.x+this.x}};const b=Object.assign({x:4},a);return b.f()===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter :
    observe "function go(){const a={__proto__:{get x(){return this.y}},y:9,get z(){return super.x}};return a.z===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem setter :
    observe "function go(){const a={__proto__:{set x(v){this.y=v}},set z(v){super.x=v}};a.z=7;return a.y===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem receiver_data :
    observe "function go(){const p={x:1};const a={__proto__:p,f(){return super.x=4}};return a.f()===4&&a.x===4&&p.x===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem receiver_accessor :
    observe "function go(){let n=0;const a={__proto__:{x:1},set x(v){n++},f(){super.x=4}};try{a.f()}catch{return n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem receiver_inherited :
    observe "function go(){let n=0;const a={__proto__:{x:1},f(){super.x=4}};const b={__proto__:{set x(v){n++}}};a.f.call(b);return n===0&&b.x===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem readonly_base :
    observe "function go(){const p={};Object.defineProperty(p,'x',{value:2});const a={__proto__:p,x:3,f(){super.x=4}};a.f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem readonly_receiver :
    observe "function go(){const a={__proto__:{x:1},f(){super.x=4}};Object.defineProperty(a,'x',{value:3});a.f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem closed_receiver :
    observe "function go(){const a={f(){super.x=4}};Object.preventExtensions(a);a.f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem closed_writable :
    observe "function go(){const a={x:1,f(){super.x=4}};Object.preventExtensions(a);a.f();return a.x===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem missing_setter :
    observe "function go(){const a={__proto__:{get x(){return 3}},f(){super.x=4}};a.f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem missing_getter :
    observe "function go(){const a={__proto__:{set x(v){}},x:1,f(){return super.x}};return a.f()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem strict_get :
    observe "function go(){const a={__proto__:{get x(){return this}},f(){return super.x}};return a.f.call(3n)===3n&&a.f.call(null)===null}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem strict_set :
    observe "function go(){let r=1;const a={__proto__:{set x(v){r=this}},f(){return super.x=8}};return a.f.call(null)===8&&r===null}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem primitive_receiver :
    observe "function go(){const a={__proto__:{x:1},f(){super.x=2}};a.f.call(1)}" =
      .done (.error .typeError) := by kernel_rfl

theorem unbound :
    observe "function go(){const a={__proto__:{f(){return this}},f(){return super.f()}};const f=a.f;return f()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound :
    observe "function go(){const a={__proto__:{f(){return this}},f(){return super.f()}};const o={};return a.f.bind(o)()===o}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem arrow :
    observe "function go(){const a={__proto__:{get x(){return this}},f(){return ()=>super.x}};const b={};const g=a.f.call(b);return g.call(a)===b}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem arrow_live :
    observe "function go(){const a={__proto__:{x:1},f(){return ()=>super.x}};const next=a.f();Object.setPrototypeOf(a,{x:2});return next()===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem target_in_method :
    observe "function go(){const a={__proto__:{x:1},f(){return ()=>new.target===undefined&&super.x===1}};return a.f()()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nested_home :
    observe "function go(){const a={__proto__:{x:1},f(){return {__proto__:{x:2},g(){return super.x}}}};return a.f().g()===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem computed_name_outer :
    observe "function go(){const a={__proto__:{k:'foo'},f(){return {[super.k](){return 7}}}};return a.f().foo()===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_failure :
    observe "function go(){let n=0;const a={__proto__:{get x(){n++;throw 3n}},f(){return super.x(n++)}};try{a.f()}catch(e){return e===3n&&n===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem setter_failure :
    observe "function go(){const a={__proto__:{set x(v){this.y=v;throw 4n}},f(){super.x=3}};try{a.f()}catch(e){return e===4n&&a.y===3}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem super_call_order :
    observe "function go(){let s='';const p={get f(){s=s+'g';return function(x){s=s+'f';return this}}};const a={__proto__:p,f(){return super.f(s=s+'a')}};return a.f()===a&&s==='gaf'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem dynamic_key :
    observe "function go(){const a={__proto__:{x:1},f(){return super[k()]}};const k=()=>{Object.setPrototypeOf(a,{x:2});return 'x'};return a.f()===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_once :
    observe "function go(){let n=0;const a={__proto__:{x:1},f(){return super[this.k()]++},k(){n++;return 'x'}};return a.f()===1&&a.x===2&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem rhs_base :
    observe "function go(){let n=0;const a={__proto__:{set x(v){n=1}},f(){super.x=this.g()},g(){Object.setPrototypeOf(this,{set x(v){n=2}});return 4}};a.f();return n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem resolver_store :
    observe "function go(){const a={__proto__:{x:3},f(){return super.x+=this.g()},g(){Object.setPrototypeOf(this,null);return 1}};return a.f()===4&&a.x===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem increment :
    observe "function go(){const a={__proto__:{x:4n},x:99n,f(){return ++super.x}};return a.f()===5n&&a.x===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem logical_skip :
    observe "function go(){const a={__proto__:{x:4},f(){return super.x??=this.g()},g(){throw 1}};return a.f()===4&&!Object.hasOwn(a,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem logical_write :
    observe "function go(){const a={__proto__:{x:0},f(){return super.x||=9}};return a.f()===9&&a.x===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem delete_super :
    observe "function go(){const a={__proto__:{x:1},f(){return delete super.x}};a.f()}" =
      .done (.error .referenceError) := by kernel_rfl

theorem delete_no_convert :
    observe "function go(){let n=0;const k={toString(){n++;return 'x'}};const a={__proto__:null,f(){return delete super[k]}};try{a.f()}catch{return n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem delete_eval :
    observe "function go(){let n=0;const a={f(){return delete super[n++]}};try{a.f()}catch{return n===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem delete_failure :
    observe "function go(){const a={f(){return delete super[this.g()]},g(){throw 42n}};try{a.f()}catch(e){return e===42n}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem null_read :
    observe "function go(){const a={__proto__:null,x:2,f(){return super.x}};a.f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem null_rhs :
    observe "function go(){let n=0;const a={__proto__:null,f(){super.x=++n}};try{a.f()}catch{return n===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem null_rhs_throw :
    observe "function go(){const a={__proto__:null,f(){super.x=this.g()},g(){throw 2n}};try{a.f()}catch(e){return e===2n}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_extension :
    observe "function go(){const a={f(){super[2]=9}};const b=[];a.f.call(b);return b.length===3&&b[2]===9}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem array_shrink :
    observe "function go(){const a={f(){super.length=1}};const b=[1,2];a.f.call(b);return b.length===1&&b[1]===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem locked_length :
    observe "function go(){const a={f(){super.length=-1}};const b=[];Object.defineProperty(b,'length',{writable:false});a.f.call(b)}" =
      .done (.error .typeError) := by kernel_rfl

theorem legacy_get :
    observe "function go(){const p={};const a={__proto__:p,f(){return super.__proto__}};const y={};const b={__proto__:y};return a.f.call(b)===y}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem legacy_set :
    observe "function go(){const p={};const a={__proto__:p,f(x){return super.__proto__=x}};const y={};const b={};return a.f.call(b,y)===y&&Object.getPrototypeOf(b)===y&&Object.getPrototypeOf(a)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem constructor :
    observe "function go(){const a={__proto__:{F:function(x){this.x=x}},f(){return new super.F(2)}};return a.f().x===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem tdz_index :
    observe "function go(){const a={f(){return super[k];let k='x'}};a.f()}" =
      .done (.error .referenceError) := by kernel_rfl

theorem orphan :
    observe "function go(){return super.x}" =
      .parsedError := by kernel_rfl

theorem orphan_in_arrow :
    observe "function go(){return ()=>super.x}" =
      .parsedError := by kernel_rfl

theorem ordinary_boundary :
    observe "function go(){return {f(){return function(){return super.x}}}}" =
      .parsedError := by kernel_rfl

theorem bare :
    observe "function go(){return {f(){return super}}}" =
      .parsedError := by kernel_rfl

theorem dot_bad :
    observe "function go(){return {f(){return super.0}}}" =
      .parsedError := by kernel_rfl

theorem illegal_call :
    observe "function go(){return {f(){return super()}}}" =
      .parsedError := by kernel_rfl

theorem early_key :
    observe "function go(){return {[super.x](){}}}" =
      .parsedError := by kernel_rfl

theorem unsupported_key :
    observe "function go(){const a={f(){return super[{}]}};return a.f()}" =
      .blocked "property key conversion" := by kernel_rfl

end JsProof.Flow.SuperTests

#print axioms JsProof.Flow.SuperTests.plain_data
#print axioms JsProof.Flow.SuperTests.computed
#print axioms JsProof.Flow.SuperTests.numeric_key
#print axioms JsProof.Flow.SuperTests.ancestor
#print axioms JsProof.Flow.SuperTests.missing
#print axioms JsProof.Flow.SuperTests.method
#print axioms JsProof.Flow.SuperTests.nested_method
#print axioms JsProof.Flow.SuperTests.transfer_home
#print axioms JsProof.Flow.SuperTests.copy_home
#print axioms JsProof.Flow.SuperTests.getter
#print axioms JsProof.Flow.SuperTests.setter
#print axioms JsProof.Flow.SuperTests.receiver_data
#print axioms JsProof.Flow.SuperTests.receiver_accessor
#print axioms JsProof.Flow.SuperTests.receiver_inherited
#print axioms JsProof.Flow.SuperTests.readonly_base
#print axioms JsProof.Flow.SuperTests.readonly_receiver
#print axioms JsProof.Flow.SuperTests.closed_receiver
#print axioms JsProof.Flow.SuperTests.closed_writable
#print axioms JsProof.Flow.SuperTests.missing_setter
#print axioms JsProof.Flow.SuperTests.missing_getter
#print axioms JsProof.Flow.SuperTests.strict_get
#print axioms JsProof.Flow.SuperTests.strict_set
#print axioms JsProof.Flow.SuperTests.primitive_receiver
#print axioms JsProof.Flow.SuperTests.unbound
#print axioms JsProof.Flow.SuperTests.bound
#print axioms JsProof.Flow.SuperTests.arrow
#print axioms JsProof.Flow.SuperTests.arrow_live
#print axioms JsProof.Flow.SuperTests.target_in_method
#print axioms JsProof.Flow.SuperTests.nested_home
#print axioms JsProof.Flow.SuperTests.computed_name_outer
#print axioms JsProof.Flow.SuperTests.getter_failure
#print axioms JsProof.Flow.SuperTests.setter_failure
#print axioms JsProof.Flow.SuperTests.super_call_order
#print axioms JsProof.Flow.SuperTests.dynamic_key
#print axioms JsProof.Flow.SuperTests.key_once
#print axioms JsProof.Flow.SuperTests.rhs_base
#print axioms JsProof.Flow.SuperTests.resolver_store
#print axioms JsProof.Flow.SuperTests.increment
#print axioms JsProof.Flow.SuperTests.logical_skip
#print axioms JsProof.Flow.SuperTests.logical_write
#print axioms JsProof.Flow.SuperTests.delete_super
#print axioms JsProof.Flow.SuperTests.delete_no_convert
#print axioms JsProof.Flow.SuperTests.delete_eval
#print axioms JsProof.Flow.SuperTests.delete_failure
#print axioms JsProof.Flow.SuperTests.null_read
#print axioms JsProof.Flow.SuperTests.null_rhs
#print axioms JsProof.Flow.SuperTests.null_rhs_throw
#print axioms JsProof.Flow.SuperTests.array_extension
#print axioms JsProof.Flow.SuperTests.array_shrink
#print axioms JsProof.Flow.SuperTests.locked_length
#print axioms JsProof.Flow.SuperTests.legacy_get
#print axioms JsProof.Flow.SuperTests.legacy_set
#print axioms JsProof.Flow.SuperTests.constructor
#print axioms JsProof.Flow.SuperTests.tdz_index
#print axioms JsProof.Flow.SuperTests.orphan
#print axioms JsProof.Flow.SuperTests.orphan_in_arrow
#print axioms JsProof.Flow.SuperTests.ordinary_boundary
#print axioms JsProof.Flow.SuperTests.bare
#print axioms JsProof.Flow.SuperTests.dot_bad
#print axioms JsProof.Flow.SuperTests.illegal_call
#print axioms JsProof.Flow.SuperTests.early_key
#print axioms JsProof.Flow.SuperTests.unsupported_key
