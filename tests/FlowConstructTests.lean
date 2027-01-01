import FlowSpecs
import Test262Reflexivity

/-! Construction, argument order, lexical new.target and explicit newTarget. -/
set_option maxHeartbeats 52000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ConstructTests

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

theorem fresh_receiver :
    observe "function go(){const C=function(x){this.x=x};const a=new C(1n);const b=new C(2n);return a!==b&&a.x===1n&&b.x===2n&&Object.getPrototypeOf(a)===C.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_new :
    observe "function go(){const o=new C(7n);return o.x===7n&&o.constructor===C&&C.prototype.constructor===C&&Object.getPrototypeOf(o)===C.prototype}function C(x){this.x=x}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_distinct :
    observe "function go(){return A.prototype!==B.prototype&&A.prototype.constructor===A&&B.prototype.constructor===B}function A(){}function B(){}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_write :
    observe "function go(){const p={y:3n};Box.prototype=p;return new Box().y===3n&&Object.getPrototypeOf(new Box)===p}function Box(){}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem without_args :
    observe "function go(){const C=function(){this.a=1n};return (new C).a===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem newline_before_args :
    observe "function go(){const C=function(a){this.a=a};return new C\n(3n).a===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem member :
    observe "function go(){const box={C:function(){this.x=new.target}};return new box.C().x===box.C&&new box['C']().x===box.C}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem grouped_call :
    observe "function go(){const f=()=>function(){this.x=3n};return new (f())().x===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem function_expression :
    observe "function go(){return new function C(){this.x=new.target===C}().x}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem new_twice :
    observe "function go(){const C=function(){return function(x){this.x=x}};return new new C()(5n).x===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem member_from_new :
    observe "function go(){const C=function(){this.D=function(x){this.x=x}};return new new C().D(9n).x===9n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem post_new_call :
    observe "function go(){const C=function(){return x=>x};return new C()(42n)===42n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prototype_change :
    observe "function go(){const C=function(){};const a=new C;const p=C.prototype;C.prototype={k:3};const b=new C;return Object.getPrototypeOf(a)===p&&Object.getPrototypeOf(b)===C.prototype&&b.k===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prototype_fallback :
    observe "function go(){const C=function(){};C.prototype=null;const a=new C;C.prototype=3n;return Object.getPrototypeOf(a)===Object.getPrototypeOf({})&&Object.getPrototypeOf(new C)===Object.getPrototypeOf(a)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prototype_getter :
    observe "function go(){const C=function(a){this.n=a};C.prototype={get x(){return this.n}};return new C(8n).x===8n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prototype_setter :
    observe "function go(){const C=function(a){this.n=a};C.prototype={set n(v){this.y=v+1n}};const a=new C(3n);return a.y===4n&&!Object.hasOwn(a,'n')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_receiver :
    observe "function go(){const C=function(a){this.n=a};C.prototype={f(){return this.n}};return new C(5n).f()===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem return_object :
    observe "function go(){const o={};const C=function(){this.x=2;return o};return new C()===o&&o.x===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem return_callable :
    observe "function go(){const f=()=>1n;const C=function(){return f};return new C===f&&new C()()===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem return_primitive :
    observe "function go(){const C=function(v){this.x=v;return v};return new C(null).x===null&&new C(0n).x===0n&&new C(false).x===false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem return_finally :
    observe "function go(){const o={};const C=function(){try{return o}finally{this.x=2n;return 0}};return new C().x===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem throw_visible :
    observe "function go(){let seen;const C=function(){seen=this;this.x=1n;throw this};try{new C()}catch(e){return e===seen&&e.x===1n&&Object.getPrototypeOf(e)===C.prototype}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem ordinary_target :
    observe "function go(){const f=function(){return new.target};return f()===undefined&&new f===f&&new.target===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem arrow_capture :
    observe "function go(){const C=function(){return ()=>new.target};const f=new C();return f()===C&&f.call({})===C&&C()()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nested_ordinary :
    observe "function go(){const C=function(){return function(){return new.target}};const f=new C();return f()===undefined&&new f===f}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nested_method :
    observe "function go(){const C=function(){return {f(){return new.target},g:()=>new.target}};const a=new C;return a.f()===undefined&&a.g()===C}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem target_restore :
    observe "function go(){const C=function(){this.outer=new.target;const f=function(){this.inner=new.target};this.i=new f;this.after=new.target};const c=new C;return c.outer===C&&c.after===C&&c.i.inner!==C&&new.target===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem target_as_constructor :
    observe "function go(){const C=function(x){if(x)return new new.target(false);this.x=1};return new C(true).x===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem target_not_callable :
    observe "function go(){return new new.target()}" =
      .done (.error .typeError) := by kernel_rfl

theorem arrow_not_constructor :
    observe "function go(){const f=()=>({});return new f}" =
      .done (.error .typeError) := by kernel_rfl

theorem method_not_constructor :
    observe "function go(){const o={f(){}};return new o.f()}" =
      .done (.error .typeError) := by kernel_rfl

theorem native_not_constructor :
    observe "function go(){const a=[];return new a.map()}" =
      .done (.error .typeError) := by kernel_rfl

theorem bound_non_constructor :
    observe "function go(){const f=(()=>0).bind({});return new f(1)}" =
      .done (.error .typeError) := by kernel_rfl

theorem non_callable :
    observe "function go(){return new (3)()}" =
      .done (.error .typeError) := by kernel_rfl

theorem arg_before_type :
    observe "function go(){let n=0;try{new (null)(n++)}catch{return n===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem arg_throw_first :
    observe "function go(){const fail=()=>{throw 9n};try{new (null)(fail())}catch(e){return e===9n}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem target_before_args :
    observe "function go(){let n=0;const o={get C(){throw 7n}};try{new o.C(++n)}catch(e){return e===7n&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem get_before_args :
    observe "function go(){let s='';const C=function(v){s=s+'c';this.x=v};const o={get C(){s=s+'g';return C}};const a=()=>{s=s+'a';return 7n};const t=new o.C(a());return s==='gac'&&t.x===7n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prototype_after_args :
    observe "function go(){const C=function(){};const p={x:7};return new C(C.prototype=p).x===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_target :
    observe "function go(){const self={};const C=function(a,b){this.s=a+b;this.t=new.target};const B=C.bind(self,4n);const x=new B(5n);return x.s===9n&&self.s===undefined&&x.t===C&&Object.getPrototypeOf(x)===C.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_prefix :
    observe "function go(){const C=function(a,b,c){this.x=a+b+c;this.t=new.target};const A=C.bind(null,'a');const B=A.bind(null,'b');B.prototype={};const o=new B('c');return o.x==='abc'&&o.t===C&&Object.getPrototypeOf(o)===C.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_default :
    observe "function go(){const C=function(x){this.x=x;this.t=new.target};const a=Reflect.construct(C,[8n]);return a.x===8n&&a.t===C&&Object.getPrototypeOf(a)===C.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_foreign :
    observe "function go(){const C=function(x){this.x=x;this.t=new.target};const D=function(){throw 1};const a=Reflect.construct(C,[8n],D);return a.x===8n&&a.t===D&&Object.getPrototypeOf(a)===D.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_mid :
    observe "function go(){const C=function(){this.t=new.target};const A=C.bind(null);const B=A.bind(null);const a=Reflect.construct(B,[],A);return a.t===C&&Object.getPrototypeOf(a)===C.prototype}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_foreign_bound :
    observe "function go(){const C=function(){this.t=new.target};const A=C.bind(null);const D=(function(){}).bind(null);const a=Reflect.construct(A,[],D);return a.t===D&&Object.getPrototypeOf(a)===Object.getPrototypeOf({})}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_order :
    observe "function go(){let s='';const C=function(x){s=s+'c';this.x=x};const D=C.bind(null);const p={};Object.defineProperty(D,'prototype',{get(){s=s+'p';return p}});const args={get length(){s=s+'l';return 1},get 0(){s=s+'i';return 2n}};const a=Reflect.construct(C,args,D);return s==='lipc'&&a.x===2n&&Object.getPrototypeOf(a)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_proto_throw :
    observe "function go(){let n=0;const C=function(){n=1};const D=C.bind(null);Object.defineProperty(D,'prototype',{get(){throw 7n}});try{Reflect.construct(C,[],D)}catch(e){return e===7n&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_list_throw :
    observe "function go(){let n=0;const C=function(){n=1};const D=C.bind(null);Object.defineProperty(D,'prototype',{get(){n=2;return {}}});const args={get length(){throw 3n}};try{Reflect.construct(C,args,D)}catch(e){return e===3n&&n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_invalid_target :
    observe "function go(){let n=0;const args={get length(){n++}};try{Reflect.construct(()=>1,args)}catch{return n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_invalid_new :
    observe "function go(){let n=0;const args={get length(){n++}};try{Reflect.construct(function(){},args,()=>0)}catch{return n===0}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_undefined :
    observe "function go(){const C=function(){};return Reflect.construct(C,[],undefined)}" =
      .done (.error .typeError) := by kernel_rfl

theorem reflect_primitive_list :
    observe "function go(){const C=function(){};return Reflect.construct(C,'abc')}" =
      .done (.error .typeError) := by kernel_rfl

theorem reflect_null_list :
    observe "function go(){return Reflect.construct(function(){},null)}" =
      .done (.error .typeError) := by kernel_rfl

theorem reflect_one :
    observe "function go(){return Reflect.construct(function(){})}" =
      .done (.error .typeError) := by kernel_rfl

theorem reflect_shadow :
    observe "function go(){const Reflect={construct(x){return this===Reflect&&x===1}};return Reflect.construct(1)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reflect_temporal_dead_zone :
    observe "function go(){return Reflect.construct();const Reflect={}}" =
      .done (.error .referenceError) := by kernel_rfl

theorem target_assignment :
    observe "function go(){new.target=0}" =
      .parsedError := by kernel_rfl

theorem target_increment :
    observe "function go(){new.target++}" =
      .parsedError := by kernel_rfl

theorem no_operand :
    observe "function go(){return new;}" =
      .parsedError := by kernel_rfl

theorem invalid_meta :
    observe "function go(){return new.constructor}" =
      .parsedError := by kernel_rfl

theorem invalid_prefix :
    observe "function go(){return new typeof f}" =
      .parsedError := by kernel_rfl

theorem invalid_negation :
    observe "function go(){return new -1}" =
      .parsedError := by kernel_rfl

theorem invalid_postfix :
    observe "function go(){const C=function(){};return new C()++}" =
      .parsedError := by kernel_rfl

theorem prototype_callable :
    observe "function go(){const C=function(){};C.prototype=function(){};return new C}" =
      .blocked "prototype is a function" := by kernel_rfl

end JsProof.Flow.ConstructTests

#print axioms JsProof.Flow.ConstructTests.fresh_receiver
#print axioms JsProof.Flow.ConstructTests.static_new
#print axioms JsProof.Flow.ConstructTests.static_distinct
#print axioms JsProof.Flow.ConstructTests.static_write
#print axioms JsProof.Flow.ConstructTests.without_args
#print axioms JsProof.Flow.ConstructTests.newline_before_args
#print axioms JsProof.Flow.ConstructTests.member
#print axioms JsProof.Flow.ConstructTests.grouped_call
#print axioms JsProof.Flow.ConstructTests.function_expression
#print axioms JsProof.Flow.ConstructTests.new_twice
#print axioms JsProof.Flow.ConstructTests.member_from_new
#print axioms JsProof.Flow.ConstructTests.post_new_call
#print axioms JsProof.Flow.ConstructTests.prototype_change
#print axioms JsProof.Flow.ConstructTests.prototype_fallback
#print axioms JsProof.Flow.ConstructTests.prototype_getter
#print axioms JsProof.Flow.ConstructTests.prototype_setter
#print axioms JsProof.Flow.ConstructTests.method_receiver
#print axioms JsProof.Flow.ConstructTests.return_object
#print axioms JsProof.Flow.ConstructTests.return_callable
#print axioms JsProof.Flow.ConstructTests.return_primitive
#print axioms JsProof.Flow.ConstructTests.return_finally
#print axioms JsProof.Flow.ConstructTests.throw_visible
#print axioms JsProof.Flow.ConstructTests.ordinary_target
#print axioms JsProof.Flow.ConstructTests.arrow_capture
#print axioms JsProof.Flow.ConstructTests.nested_ordinary
#print axioms JsProof.Flow.ConstructTests.nested_method
#print axioms JsProof.Flow.ConstructTests.target_restore
#print axioms JsProof.Flow.ConstructTests.target_as_constructor
#print axioms JsProof.Flow.ConstructTests.target_not_callable
#print axioms JsProof.Flow.ConstructTests.arrow_not_constructor
#print axioms JsProof.Flow.ConstructTests.method_not_constructor
#print axioms JsProof.Flow.ConstructTests.native_not_constructor
#print axioms JsProof.Flow.ConstructTests.bound_non_constructor
#print axioms JsProof.Flow.ConstructTests.non_callable
#print axioms JsProof.Flow.ConstructTests.arg_before_type
#print axioms JsProof.Flow.ConstructTests.arg_throw_first
#print axioms JsProof.Flow.ConstructTests.target_before_args
#print axioms JsProof.Flow.ConstructTests.get_before_args
#print axioms JsProof.Flow.ConstructTests.prototype_after_args
#print axioms JsProof.Flow.ConstructTests.bound_target
#print axioms JsProof.Flow.ConstructTests.bound_prefix
#print axioms JsProof.Flow.ConstructTests.reflect_default
#print axioms JsProof.Flow.ConstructTests.reflect_foreign
#print axioms JsProof.Flow.ConstructTests.reflect_mid
#print axioms JsProof.Flow.ConstructTests.reflect_foreign_bound
#print axioms JsProof.Flow.ConstructTests.reflect_order
#print axioms JsProof.Flow.ConstructTests.reflect_proto_throw
#print axioms JsProof.Flow.ConstructTests.reflect_list_throw
#print axioms JsProof.Flow.ConstructTests.reflect_invalid_target
#print axioms JsProof.Flow.ConstructTests.reflect_invalid_new
#print axioms JsProof.Flow.ConstructTests.reflect_undefined
#print axioms JsProof.Flow.ConstructTests.reflect_primitive_list
#print axioms JsProof.Flow.ConstructTests.reflect_null_list
#print axioms JsProof.Flow.ConstructTests.reflect_one
#print axioms JsProof.Flow.ConstructTests.reflect_shadow
#print axioms JsProof.Flow.ConstructTests.reflect_temporal_dead_zone
#print axioms JsProof.Flow.ConstructTests.target_assignment
#print axioms JsProof.Flow.ConstructTests.target_increment
#print axioms JsProof.Flow.ConstructTests.no_operand
#print axioms JsProof.Flow.ConstructTests.invalid_meta
#print axioms JsProof.Flow.ConstructTests.invalid_prefix
#print axioms JsProof.Flow.ConstructTests.invalid_negation
#print axioms JsProof.Flow.ConstructTests.invalid_postfix
#print axioms JsProof.Flow.ConstructTests.prototype_callable
