import FlowSpecs
import Test262Reflexivity

/-! Kernel reductions for strict deletion, key evaluation and aliases. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.DeleteTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 192 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem remove_name :
    observe "function go(){const f=x=>x+1n;const g=f;return delete g.name&&!Object.hasOwn(f,'name')&&f.name===''&&g(2n)===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem remove_arity :
    observe "function go(){const f=(x,y)=>x+y;const g=f;return delete f['length']&&g.length===0&&g.name==='f'&&g(1n,2n)===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem delete_twice :
    observe "function go(){const f=()=>3n;return delete f.name&&delete f.name&&Object.getOwnPropertyDescriptor(f,'name')===undefined&&f()===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherited_name :
    observe "function go(){const f=()=>0;delete f.name;f.name='g'}" =
      .done (.error .typeError) := by kernel_rfl

theorem inherited_arity :
    observe "function go(){const f=x=>x;delete f.length;f.length=3}" =
      .done (.error .typeError) := by kernel_rfl

theorem restore_name :
    observe "function go(){const f=()=>3n;const g=f;delete f.name;Object.defineProperty(g,'name',{value:'restored'});return f.name==='restored'&&f()===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fixed_name :
    observe "function go(){const f=()=>3n;Object.defineProperty(f,'name',{configurable:false});delete f.name}" =
      .done (.error .typeError) := by kernel_rfl

theorem absent :
    observe "function go(){const o={};Object.preventExtensions(o);return delete o.x&&!Object.hasOwn(o,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem closed :
    observe "function go(){const o={x:1n};Object.preventExtensions(o);return delete o.x&&!Object.hasOwn(o,'x')&&!Object.isExtensible(o)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem actual_base :
    observe "function go(){const p={x:1n};const o={__proto__:p,x:2n};return delete (o.x)&&o.x===1n&&delete o.x&&p.x===1n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_getter :
    observe "function go(){const o={};let count=0;Object.defineProperty(o,'x',{get:()=>++count,configurable:true});return delete o.x&&count===0&&o.x===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_setter :
    observe "function go(){const o={};let count=0;Object.defineProperty(o,'x',{set:v=>count=v,configurable:true});return delete o.x&&count===0&&!Object.hasOwn(o,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fixed_accessor :
    observe "function go(){const o={};let count=0;Object.defineProperty(o,'x',{get:()=>++count});try{delete o.x}catch{return count===0&&Object.hasOwn(o,'x')}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem base_before_key :
    observe "function go(){let order=0;const o={x:1n};const b=()=>{order=order*10+1;return o};const k=()=>{order=order*10+2;return 'x'};return delete b()[k()]&&order===12&&!Object.hasOwn(o,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_rebind :
    observe "function go(){let o={x:1n};const a=o;const k=()=>{o={x:2n};return 'x'};return delete o[k()]&&o.x===2n&&!Object.hasOwn(a,'x')}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem key_abrupt :
    observe "function go(){const o={x:1n};const k=()=>{o.y=2n;throw 9n};try{delete o[k()]}catch(v){return v===9n&&o.y===2n&&o.x===1n}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem null_after_key :
    observe "function go(){let n=0n;const k=()=>++n;try{delete null[k()]}catch{return n===1n}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem null_base :
    observe "function go(){delete null.x}" =
      .done (.error .typeError) := by kernel_rfl

theorem index_hole :
    observe "function go(){const a=[1n,2n];const b=a;return delete a[0]&&b.length===2&&!Object.hasOwn(b,0)&&b[1]===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem locked_size :
    observe "function go(){const a=[1n];delete a.length}" =
      .done (.error .typeError) := by kernel_rfl

theorem escape_arrow :
    observe "function go(){const o={v:1n};const f=()=>o.v;const a=o;return delete a.v&&f()===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem not_reference :
    observe "function go(){let n=0n;const f=()=>++n;return delete f()&&delete (n=2n)&&n===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem copied :
    observe "function go(){const o={x:1n,y:2n};delete o.x;const c=Object.assign({},o);return !Object.hasOwn(c,'x')&&c.y===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem legacy_own :
    observe "function go(){const p={};const o={__proto__:p,['__proto__']:1n};return delete o.__proto__&&o.__proto__===p&&Object.getPrototypeOf(o)===p}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem string_char :
    observe "function go(){return delete 'hi'[1]}" =
      .done (.error .typeError) := by kernel_rfl

theorem string_length :
    observe "function go(){return delete 'hi'.length}" =
      .done (.error .typeError) := by kernel_rfl

theorem primitive_miss :
    observe "function go(){return delete 'hi'['01']&&delete 'hi'[2]&&delete (3n).x&&delete true.x}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem binding :
    observe "function go(){const x=1;delete x}" =
      .parsedError := by kernel_rfl

theorem grouped_binding :
    observe "function go(){let x;delete ((x))}" =
      .parsedError := by kernel_rfl

theorem undefined_binding :
    observe "function go(){delete undefined}" =
      .parsedError := by kernel_rfl

theorem hidden_function :
    observe "function go(){delete go.name}" =
      .blocked "omitted own descriptor" := by kernel_rfl

end JsProof.Flow.DeleteTests

#print axioms JsProof.Flow.DeleteTests.remove_name
#print axioms JsProof.Flow.DeleteTests.remove_arity
#print axioms JsProof.Flow.DeleteTests.delete_twice
#print axioms JsProof.Flow.DeleteTests.inherited_name
#print axioms JsProof.Flow.DeleteTests.inherited_arity
#print axioms JsProof.Flow.DeleteTests.restore_name
#print axioms JsProof.Flow.DeleteTests.fixed_name
#print axioms JsProof.Flow.DeleteTests.absent
#print axioms JsProof.Flow.DeleteTests.closed
#print axioms JsProof.Flow.DeleteTests.actual_base
#print axioms JsProof.Flow.DeleteTests.no_getter
#print axioms JsProof.Flow.DeleteTests.no_setter
#print axioms JsProof.Flow.DeleteTests.fixed_accessor
#print axioms JsProof.Flow.DeleteTests.base_before_key
#print axioms JsProof.Flow.DeleteTests.key_rebind
#print axioms JsProof.Flow.DeleteTests.key_abrupt
#print axioms JsProof.Flow.DeleteTests.null_after_key
#print axioms JsProof.Flow.DeleteTests.null_base
#print axioms JsProof.Flow.DeleteTests.index_hole
#print axioms JsProof.Flow.DeleteTests.locked_size
#print axioms JsProof.Flow.DeleteTests.escape_arrow
#print axioms JsProof.Flow.DeleteTests.not_reference
#print axioms JsProof.Flow.DeleteTests.copied
#print axioms JsProof.Flow.DeleteTests.legacy_own
#print axioms JsProof.Flow.DeleteTests.string_char
#print axioms JsProof.Flow.DeleteTests.string_length
#print axioms JsProof.Flow.DeleteTests.primitive_miss
#print axioms JsProof.Flow.DeleteTests.binding
#print axioms JsProof.Flow.DeleteTests.grouped_binding
#print axioms JsProof.Flow.DeleteTests.undefined_binding
#print axioms JsProof.Flow.DeleteTests.hidden_function
