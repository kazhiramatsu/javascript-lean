import FlowSpecs
import Test262Reflexivity

/-! Kernel reductions for observable properties on arrow functions. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.FunctionDataTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 96 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem defaults :
    observe "function go(){const f=(x,y)=>x;const d=Object.getOwnPropertyDescriptor(f,'name');return d.value==='f'&&!d.writable&&!d.enumerable&&d.configurable&&Object.hasOwn(f,'length')&&!Object.hasOwn(f,'prototype')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem arity :
    observe "function go(){let f=(x,y)=>y;const d=Object.getOwnPropertyDescriptor(f,'length');return d.value===2&&!d.writable&&!d.enumerable&&d.configurable&&f(2n,3n)===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem all_descriptors :
    observe "function go(){const f=()=>4n;const ds=Object.getOwnPropertyDescriptors(f);return ds.name.value==='f'&&ds.length.value===0&&!Object.hasOwn(ds,'prototype')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem name_strict :
    observe "function go(){const f=()=>0;f.name='x'}" =
      .done (.error .typeError) := by kernel_rfl

theorem length_strict :
    observe "function go(){const f=x=>x;f.length=3}" =
      .done (.error .typeError) := by kernel_rfl

theorem replace_title :
    observe "function go(){const f=x=>x+1n;const alias=f;Object.defineProperty(f,'name',{value:'g',writable:true});alias.name='h';return f.name==='h'&&f===alias&&f(2n)===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem replace_arity :
    observe "function go(){let x=0n;const f=v=>x+=v;Object.defineProperty(f,'length',{value:0});return f.length===0&&f(3n)===3n&&x===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem accessor_title :
    observe "function go(){let n=0n;const f=()=>++n;Object.defineProperty(f,'name',{get:()=>++n});let d=Object.getOwnPropertyDescriptor(f,'name');return n===0n&&f.name===1n&&d.get()===2n&&f()===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem setter_title :
    observe "function go(){let n=0n;const f=()=>n;Object.defineProperty(f,'name',{set:v=>n=v});f.name=7n;return f()===7n&&f.name===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_receiver :
    observe "function read(){return this}function go(){const f=()=>0;Object.defineProperty(f,'value',{get:read});return f.value===f}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem separate :
    observe "function go(){const f=()=>3n;const g=()=>4n;f.count=1n;g.count=f.count++;return f.count===2n&&g.count===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem enumeration :
    observe "function go(){const f=()=>1n;f.label='a';const copy=Object.assign({},f);return copy.label==='a'&&!Object.hasOwn(copy,'name')&&!Object.hasOwn(copy,'length')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bulk :
    observe "function go(){const f=x=>x;Object.defineProperties(f,{name:{value:3n},extra:{value:4n}});return f.name+f.extra===7n&&f(1n)===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem closed_function :
    observe "function go(){const f=()=>3n;Object.preventExtensions(f);try{f.x=5n}catch{}return !Object.isExtensible(f)&&!Object.hasOwn(f,'x')&&f()===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherited_call :
    observe "function go(){const f=()=>0;return typeof f.call==='function'&&!Object.hasOwn(f,'call')&&f.call(null)===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shared_prototype :
    observe "function go(){const f=()=>0;const g=function(){};const p=Object.getPrototypeOf(f);return typeof p==='function'&&Object.getPrototypeOf(g)===p&&p.call(null)===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem slot_assignment :
    observe "function go(){const f=()=>1;const g=()=>2;Object.assign(f,{call:g});return f.call()===2&&Object.hasOwn(f,'call')}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.FunctionDataTests

#print axioms JsProof.Flow.FunctionDataTests.defaults
#print axioms JsProof.Flow.FunctionDataTests.arity
#print axioms JsProof.Flow.FunctionDataTests.all_descriptors
#print axioms JsProof.Flow.FunctionDataTests.name_strict
#print axioms JsProof.Flow.FunctionDataTests.length_strict
#print axioms JsProof.Flow.FunctionDataTests.replace_title
#print axioms JsProof.Flow.FunctionDataTests.replace_arity
#print axioms JsProof.Flow.FunctionDataTests.accessor_title
#print axioms JsProof.Flow.FunctionDataTests.setter_title
#print axioms JsProof.Flow.FunctionDataTests.method_receiver
#print axioms JsProof.Flow.FunctionDataTests.separate
#print axioms JsProof.Flow.FunctionDataTests.enumeration
#print axioms JsProof.Flow.FunctionDataTests.bulk
#print axioms JsProof.Flow.FunctionDataTests.closed_function
#print axioms JsProof.Flow.FunctionDataTests.inherited_call
#print axioms JsProof.Flow.FunctionDataTests.shared_prototype
#print axioms JsProof.Flow.FunctionDataTests.slot_assignment
