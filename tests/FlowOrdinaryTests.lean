import FlowSpecs
import Test262Reflexivity

/-! Function expressions, method calls, home objects and accessors. -/
set_option maxHeartbeats 22000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.OrdinaryTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 384 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem strict_receiver :
    observe "function go(){const f=function(){return this};const o={f};return o.f()===o&&f()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem anonymous :
    observe "function go(){return (function(){return this})()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem lexical_arrow :
    observe "function go(){const host={build(){return ()=>this}};const fn=host.build();return ({fn}).fn()===host}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem borrowed :
    observe "function go(){const a={x:1n,f(){return this.x}};const b={x:2n,f:a.f};return a.f()===1n&&b.f()===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem prototype_read :
    observe "function go(){const p={f(){return this}};const o={__proto__:p};return o.f()===o}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reassigned_name :
    observe "function go(){let v=function original(){return original};const f=v;v=null;return f()===f&&f.name==='original'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow_name :
    observe "function go(){let x=1n;const f=function x(x){return x};return f(2n)===2n&&x===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem immutable_name :
    observe "function go(){const v=function fn(){fn=null};v()}" =
      .done (.error .typeError) := by kernel_rfl

theorem recursive :
    observe "function go(){let fact=function loop(n){return n===0n?1n:n*loop(n-1n)};const f=fact;fact=null;return f(4n)===24n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem mutable_closure :
    observe "function go(){let x=0n;const f=function(){return ++x};const a={f};return a.f()===1n&&f()===2n&&x===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem forward_cell :
    observe "function go(){const f=function(){return n};let n=9n;return f()===9n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem early_cell :
    observe "function go(){const f=function(){return n};return f();let n=9n}" =
      .done (.error .referenceError) := by kernel_rfl

theorem function_length :
    observe "function go(){let x=function(a,b,){return b};return x.name==='x'&&x.length===2&&x(1n)===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem constructor :
    observe "function go(){const f=function(){};const d=Object.getOwnPropertyDescriptor(f,'prototype');const c=Object.getOwnPropertyDescriptor(f.prototype,'constructor');return d.value===f.prototype&&d.writable&&!d.enumerable&&!d.configurable&&c.value===f&&c.writable&&!c.enumerable&&c.configurable}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem replace_prototype :
    observe "function go(){const f=function(){return 1n};const p=f.prototype;f.prototype=null;return p.constructor===f&&f.prototype===null&&f()===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fixed_prototype :
    observe "function go(){const f=function(){};return delete f.prototype}" =
      .done (.error .typeError) := by kernel_rfl

theorem method_shape :
    observe "function go(){const a={m(x,y){return x}};const d=Object.getOwnPropertyDescriptor(a,'m');return d.value===a.m&&d.enumerable&&d.configurable&&d.writable&&a.m.name==='m'&&a.m.length===2&&!Object.hasOwn(a.m,'prototype')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_keys :
    observe "function go(){const k='pick';const a={[k](x){return x}, ['other']:function(){return this}};return a.pick.name==='pick'&&a.pick(3n)===3n&&a.other.name==='other'&&a.other()===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem proto_key :
    observe "function go(){const o={__proto__(){return this}};return Object.hasOwn(o,'__proto__')&&o.__proto__()===o}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem names :
    observe "function go(){const obj={get(){return 1n},set(){return 2n},'str'(){return this},2(){return 3n}};return obj.get()===1n&&obj.set()===2n&&obj.str()===obj&&obj[2]()===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter :
    observe "function go(){const p={get self(){return this}};const o={__proto__:p};return o.self===o}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem pair :
    observe "function go(){const p={get x(){return this.y},set x(v){this.y=v}};const o={__proto__:p};o.x=12n;return o.x===12n&&o.y===12n&&!Object.hasOwn(o,'x')&&!Object.hasOwn(p,'y')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reverse_pair :
    observe "function go(){const o={set x(v){this.y=v},get x(){return this.y}};return (o.x=5n)===5n&&o.x===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem interrupted :
    observe "function go(){const o={get p(){return 1n},p:2n,set p(x){this.x=x}};o.p=9n;return o.p===undefined&&o.x===9n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem computed_accessor :
    observe "function go(){let n=0n;const o={get [++n](){return n},set [n++](x){n=x}};const d=Object.getOwnPropertyDescriptor(o,'1');o[1]=3n;return n===3n&&o[1]===3n&&d.get.name==='get 1'&&d.set.name==='set 1'&&d.get.length===0&&d.set.length===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_only :
    observe "function go(){const o={get p(){return 0}};o.p=1}" =
      .done (.error .typeError) := by kernel_rfl

theorem throwing :
    observe "function go(){const a={set x(v){this.saved=v;throw v}};try{a.x=4n}catch(e){return a.saved===e&&e===4n}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem assign_getter :
    observe "function go(){let n=0n;const src={get x(){return ++n}};const dst={set x(v){this.y=v+2n}};return Object.assign(dst,src)===dst&&dst.y===3n&&n===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem delete_getter :
    observe "function go(){let n=0;const o={get x(){++n;return this}};return delete o.x&&n===0&&!Object.hasOwn(o,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem callback :
    observe "function go(){const receiver={key:2n};const result=[1n,2n].map(function(x){return x+this.key},receiver);return result[0]===3n&&result[1]===4n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_parameter :
    observe "function go(){return {get x(a){return a}}}" =
      .parsedError := by kernel_rfl

theorem setter_count :
    observe "function go(){return {set x(){}}}" =
      .parsedError := by kernel_rfl

theorem setter_excess :
    observe "function go(){return {set x(a,b){}}}" =
      .parsedError := by kernel_rfl

theorem setter_trailing :
    observe "function go(){return {set x(a,){}}}" =
      .parsedError := by kernel_rfl

theorem method_duplicate :
    observe "function go(){return {m(a,a){}}}" =
      .parsedError := by kernel_rfl

theorem function_duplicate :
    observe "function go(){return function(a,a){}}" =
      .parsedError := by kernel_rfl

theorem name_reserved :
    observe "function go(){return function eval(){}}" =
      .parsedError := by kernel_rfl

theorem jump :
    observe "function go(){while(false){const o={m(){break}}}}" =
      .parsedError := by kernel_rfl

theorem unnamed_declaration :
    observe "function go(){function (){}}" =
      .parsedError := by kernel_rfl

end JsProof.Flow.OrdinaryTests

#print axioms JsProof.Flow.OrdinaryTests.strict_receiver
#print axioms JsProof.Flow.OrdinaryTests.anonymous
#print axioms JsProof.Flow.OrdinaryTests.lexical_arrow
#print axioms JsProof.Flow.OrdinaryTests.borrowed
#print axioms JsProof.Flow.OrdinaryTests.prototype_read
#print axioms JsProof.Flow.OrdinaryTests.reassigned_name
#print axioms JsProof.Flow.OrdinaryTests.shadow_name
#print axioms JsProof.Flow.OrdinaryTests.immutable_name
#print axioms JsProof.Flow.OrdinaryTests.recursive
#print axioms JsProof.Flow.OrdinaryTests.mutable_closure
#print axioms JsProof.Flow.OrdinaryTests.forward_cell
#print axioms JsProof.Flow.OrdinaryTests.early_cell
#print axioms JsProof.Flow.OrdinaryTests.function_length
#print axioms JsProof.Flow.OrdinaryTests.constructor
#print axioms JsProof.Flow.OrdinaryTests.replace_prototype
#print axioms JsProof.Flow.OrdinaryTests.fixed_prototype
#print axioms JsProof.Flow.OrdinaryTests.method_shape
#print axioms JsProof.Flow.OrdinaryTests.method_keys
#print axioms JsProof.Flow.OrdinaryTests.proto_key
#print axioms JsProof.Flow.OrdinaryTests.names
#print axioms JsProof.Flow.OrdinaryTests.getter
#print axioms JsProof.Flow.OrdinaryTests.pair
#print axioms JsProof.Flow.OrdinaryTests.reverse_pair
#print axioms JsProof.Flow.OrdinaryTests.interrupted
#print axioms JsProof.Flow.OrdinaryTests.computed_accessor
#print axioms JsProof.Flow.OrdinaryTests.getter_only
#print axioms JsProof.Flow.OrdinaryTests.throwing
#print axioms JsProof.Flow.OrdinaryTests.assign_getter
#print axioms JsProof.Flow.OrdinaryTests.delete_getter
#print axioms JsProof.Flow.OrdinaryTests.callback
#print axioms JsProof.Flow.OrdinaryTests.getter_parameter
#print axioms JsProof.Flow.OrdinaryTests.setter_count
#print axioms JsProof.Flow.OrdinaryTests.setter_excess
#print axioms JsProof.Flow.OrdinaryTests.setter_trailing
#print axioms JsProof.Flow.OrdinaryTests.method_duplicate
#print axioms JsProof.Flow.OrdinaryTests.function_duplicate
#print axioms JsProof.Flow.OrdinaryTests.name_reserved
#print axioms JsProof.Flow.OrdinaryTests.jump
#print axioms JsProof.Flow.OrdinaryTests.unnamed_declaration
