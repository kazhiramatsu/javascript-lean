import FlowSpecs
import Test262Reflexivity

/-! Check the public metadata, private call slots, getter order and first abrupt exit. -/
set_option maxHeartbeats 36000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.BoundTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 768 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem bind_identity :
    observe "function go(){const a=()=>0;const b=function(){};return a.bind===b.bind&&a.bind.name==='bind'&&a.bind.length===1&&a.bind!==a.call}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem omitted :
    observe "function go(){return (function(){return this}).bind()()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem null_self :
    observe "function go(){const f=function(){return this};return f.bind(null)()===null&&f.bind(7n)()===7n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fixed_arity :
    observe "function go(){const f=function(a,b,c){return this+a+b+c};const g=f.bind(1n,2n,3n);return g(4n)===10n&&g.length===1&&g.name==='bound f'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem static_target :
    observe "function go(){const g=target.bind('z',1n);return g.name==='bound target'&&g.length===1&&g(3n)}function target(x,y){return this==='z'&&x===1n&&y===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem ignores_receiver :
    observe "function go(){const f=function(){return this};const a={};const g=f.bind(a);return g.call({})===a&&g.apply(null,[])===a&&Reflect.apply(g,5,[])===a}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_twice :
    observe "function go(){const f=function(a,b,c){return this===0n&&a===1n&&b===2n&&c===3n};const g=f.bind(0n,1n).bind(77n,2n);return g(3n)&&g.length===1&&g.name==='bound bound f'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_many :
    observe "function go(){const f=function(a,b){return this+a+b};const g=f.bind(1n,2n).bind(null,3n).bind(20n,100n);return g(200n)===6n&&g.length===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem separate :
    observe "function go(){const f=x=>x;const a=f.bind(null,1n);const b=f.bind(null,1n);return a!==b&&a!==f&&a()===b()}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_arrow :
    observe "function go(){return (()=>this).bind(5n)()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_method :
    observe "function go(){const o={x:2n,f(a){return this.x+a}};const g=o.f.bind({x:4n});return g.call(o,1n)===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem closure_cells :
    observe "function go(){let a=0n;const f=x=>a+=x;const g=f.bind(null,2n);return g()===2n&&f(1n)===3n&&g()===5n&&a===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem receiver_mutation :
    observe "function go(){const o={n:0n};const f=function(x){this.n+=x;return this.n};const g=f.bind(o,4n);return g()===4n&&g()===8n&&o.n===8n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem callback :
    observe "function go(){const f=function(a,x,k){return this.v+a+x+k};const g=f.bind({v:1},2);const a=[3,4].map(g,{v:0});return a[0]===6&&a[1]===8}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reduce_bound :
    observe "function go(){const f=function(x,y){return this+x+y};return [3n,4n].reduce(f.bind(1n),0n)===9n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bind_borrowed :
    observe "function go(){const f=function(x){return this+x};return f.bind.call(f,2n,1n)()===3n&&f.bind.apply(f,[4n,1n])()===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bind_native :
    observe "function go(){const f=function(x){return this+x};const run=f.call.bind(f,4n);return run.name==='bound call'&&run(1n)===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bind_intrinsic_array :
    observe "function go(){const map=[].map.bind([1n,2n]);const a=map(x=>x+1n);return a[0]===2n&&a[1]===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bad_target :
    observe "function go(){const f=()=>0;f.bind.call({},0)}" =
      .done (.error .typeError) := by kernel_rfl

theorem bare_bind :
    observe "function go(){const bind=(()=>0).bind;bind(1n)}" =
      .done (.error .typeError) := by kernel_rfl

theorem not_called :
    observe "function go(){let n=0n;const f=x=>++n;const g=f.bind(null,++n);return n===1n&&g()===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem eager_arguments :
    observe "function go(){let n=0n;const f=x=>x;Object.defineProperty(f,'length',{get(){++n;return 1}});const g=f.bind(++n,++n);return g()===2n&&n===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem skip_target :
    observe "function go(){let n=0n;const f=x=>x;Object.defineProperty(f,'length',{get(){++n}});try{f.bind(null,(()=>{throw 3n})())}catch(e){return e===3n&&n===0n}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem descriptor :
    observe "function go(){const f=(a,b)=>a;const g=f.bind(0n,1n);const d=Object.getOwnPropertyDescriptor(g,'length');return d.value===1&&!d.writable&&!d.enumerable&&d.configurable&&!Object.hasOwn(g,'prototype')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bound_name :
    observe "function go(){const f=function alpha(){};const g=f.bind();const d=Object.getOwnPropertyDescriptor(g,'name');return d.value==='bound alpha'&&!d.writable&&!d.enumerable&&d.configurable}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_prototype :
    observe "function go(){const f=function(){};const g=f.bind();return Object.hasOwn(f,'prototype')&&!Object.hasOwn(g,'prototype')&&g.prototype===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem deleted_length :
    observe "function go(){const f=(x,y)=>x;delete f.length;return f.bind().length===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem deleted_name :
    observe "function go(){const f=x=>x;delete f.name;return f.bind().name==='bound '}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem non_string :
    observe "function go(){const f=()=>0;Object.defineProperty(f,'name',{value:5n});return f.bind().name==='bound '}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem non_number :
    observe "function go(){const f=()=>0;Object.defineProperty(f,'length',{value:'100'});return f.bind().length===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem negative :
    observe "function go(){const f=()=>0;Object.defineProperty(f,'length',{value:-4});return f.bind().length===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fractional :
    observe "function go(){const f=()=>0;Object.defineProperty(f,'length',{value:19/4});return f.bind(null,1,2).length===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getters :
    observe "function go(){let n=0n;const f=function(){};Object.defineProperty(f,'length',{get(){n+=1n;return this===f?5:1}});Object.defineProperty(f,'name',{get(){n+=2n;return n===3n&&this===f?'ok':'bad'}});const g=f.bind(null,1);return n===3n&&g.length===4&&g.name==='bound ok'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem replace_name :
    observe "function go(){const f=function(){};Object.defineProperty(f,'length',{get(){Object.defineProperty(this,'name',{value:'after'});return 2}});const g=f.bind(null,1);return g.name==='bound after'&&g.length===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem length_throw :
    observe "function go(){let n=0n;const f=()=>++n;Object.defineProperty(f,'length',{get(){throw ++n}});Object.defineProperty(f,'name',{get(){n=5n}});try{f.bind(null)}catch(e){return e===1n&&n===1n}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem name_throw :
    observe "function go(){let n=0n;const f=()=>++n;Object.defineProperty(f,'length',{get(){return ++n}});Object.defineProperty(f,'name',{get(){throw ++n}});try{f.bind()}catch(e){return e===2n&&n===2n}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem throw_call :
    observe "function go(){const a={};const f=function(x){this.n=x;throw this};try{f.bind(a,3n)()}catch(e){return a===e&&a.n===3n}}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem callable_despite_delete :
    observe "function go(){const f=x=>x;const g=f.bind(null,9n);return delete g.name&&delete g.length&&g.name===''&&g.length===0&&g()===9n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem callable_despite_redefine :
    observe "function go(){const f=x=>x;const g=f.bind(null,9n);Object.defineProperty(g,'length',{value:9});return g.bind().length===9&&g()===9n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow :
    observe "function go(){const f=()=>3n;const original=f.bind;f.bind=()=>7n;return f.bind()===7n&&delete f.bind&&f.bind===original&&f.bind()()===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem read_only :
    observe "function go(){const f=()=>3n;const g=f.bind();g.name='other'}" =
      .done (.error .typeError) := by kernel_rfl

theorem readonly_length :
    observe "function go(){const f=()=>3n;const g=f.bind();g.length=42}" =
      .done (.error .typeError) := by kernel_rfl

theorem bind_frozen :
    observe "function go(){const f=x=>x;Object.preventExtensions(f);const g=f.bind(null,7n);return Object.isExtensible(g)&&g()===7n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem call_zero :
    observe "function go(){const f=x=>120n/x;const g=f.bind(null,0n);g(2n)}" =
      .done (.error .rangeError) := by kernel_rfl

theorem infinite :
    observe "function go(){const f=()=>0;Object.defineProperty(f,'length',{value:1/0});return f.bind(null,1,2).length===1/0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem negative_infinite :
    observe "function go(){const f=()=>0;Object.defineProperty(f,'length',{value:-1/0});return f.bind(null,1,2).length===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem nan :
    observe "function go(){const f=()=>0;Object.defineProperty(f,'length',{value:0/0});return f.bind(null,1,2).length===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem object_length :
    observe "function go(){const f=()=>0;Object.defineProperty(f,'length',{value:{valueOf(){throw 0n}}});return f.bind(null,1,2).length===0}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.BoundTests

#print axioms JsProof.Flow.BoundTests.bind_identity
#print axioms JsProof.Flow.BoundTests.omitted
#print axioms JsProof.Flow.BoundTests.null_self
#print axioms JsProof.Flow.BoundTests.fixed_arity
#print axioms JsProof.Flow.BoundTests.static_target
#print axioms JsProof.Flow.BoundTests.ignores_receiver
#print axioms JsProof.Flow.BoundTests.bound_twice
#print axioms JsProof.Flow.BoundTests.bound_many
#print axioms JsProof.Flow.BoundTests.separate
#print axioms JsProof.Flow.BoundTests.bound_arrow
#print axioms JsProof.Flow.BoundTests.bound_method
#print axioms JsProof.Flow.BoundTests.closure_cells
#print axioms JsProof.Flow.BoundTests.receiver_mutation
#print axioms JsProof.Flow.BoundTests.callback
#print axioms JsProof.Flow.BoundTests.reduce_bound
#print axioms JsProof.Flow.BoundTests.bind_borrowed
#print axioms JsProof.Flow.BoundTests.bind_native
#print axioms JsProof.Flow.BoundTests.bind_intrinsic_array
#print axioms JsProof.Flow.BoundTests.bad_target
#print axioms JsProof.Flow.BoundTests.bare_bind
#print axioms JsProof.Flow.BoundTests.not_called
#print axioms JsProof.Flow.BoundTests.eager_arguments
#print axioms JsProof.Flow.BoundTests.skip_target
#print axioms JsProof.Flow.BoundTests.descriptor
#print axioms JsProof.Flow.BoundTests.bound_name
#print axioms JsProof.Flow.BoundTests.no_prototype
#print axioms JsProof.Flow.BoundTests.deleted_length
#print axioms JsProof.Flow.BoundTests.deleted_name
#print axioms JsProof.Flow.BoundTests.non_string
#print axioms JsProof.Flow.BoundTests.non_number
#print axioms JsProof.Flow.BoundTests.negative
#print axioms JsProof.Flow.BoundTests.fractional
#print axioms JsProof.Flow.BoundTests.getters
#print axioms JsProof.Flow.BoundTests.replace_name
#print axioms JsProof.Flow.BoundTests.length_throw
#print axioms JsProof.Flow.BoundTests.name_throw
#print axioms JsProof.Flow.BoundTests.throw_call
#print axioms JsProof.Flow.BoundTests.callable_despite_delete
#print axioms JsProof.Flow.BoundTests.callable_despite_redefine
#print axioms JsProof.Flow.BoundTests.shadow
#print axioms JsProof.Flow.BoundTests.read_only
#print axioms JsProof.Flow.BoundTests.readonly_length
#print axioms JsProof.Flow.BoundTests.bind_frozen
#print axioms JsProof.Flow.BoundTests.call_zero
#print axioms JsProof.Flow.BoundTests.infinite
#print axioms JsProof.Flow.BoundTests.negative_infinite
#print axioms JsProof.Flow.BoundTests.nan
#print axioms JsProof.Flow.BoundTests.object_length
