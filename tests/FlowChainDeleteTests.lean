import FlowSpecs
import Test262Reflexivity

/-! Reference-preserving delete, computed keys, early errors and grouping. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ChainDeleteTests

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

theorem del_short :
    observe "function go(){return delete null?.x;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem del_deep :
    observe "function go(){let k=0; return delete null?.a[k++] && k===0;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem del_live :
    observe "function go(){const o={x:1};return delete o?.x && !('x' in o);}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem del_index :
    observe "function go(){const o={x:1};let n=0;return delete o?.[n++,'x']&&n===1&&o.x===undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem del_getter :
    observe "function go(){let n=0;const o={get x(){n++;return 1;}};return delete o?.x && n===0 && !('x' in o);}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem del_child :
    observe "function go(){let n=0;const x={v:1};const o={get x(){n++;return x;}};return delete o?.x.v&&n===1&&x.v===undefined;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem del_call :
    observe "function go(){let n=0;let o={f(){n++;}};return delete o?.f()&&n===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem del_private_base :
    observe "function go(){class A{#v={x:1};d(o){return delete o?.#v.x;}}let a=new A();return a.d(a)&&a.d(null);}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem del_fixed :
    observe "function go(){let o={};Object.defineProperty(o,'x',{value:1});return delete o?.x;}" =
      .done (.error .typeError) := by kernel_rfl

theorem del_trap :
    observe "function go(){let n=0;const o=new Proxy({x:1},{deleteProperty(t,k){n++;return true;}});return delete o?.x&&n===1;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem del_grouped :
    observe "function go(){return delete (null?.x).y;}" =
      .done (.error .typeError) := by kernel_rfl

theorem group_assignment :
    observe "function go(){let o={a:{x:1}};(o?.a).x=3;return o.a.x===3;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem group_update :
    observe "function go(){let o={a:{x:1}};return ++(o?.a).x===2;}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem optional_lhs :
    observe "function go(){let o={};o?.x=1;}" =
      .parsedError := by kernel_rfl

theorem optional_tail_lhs :
    observe "function go(){let o={};o?.x.y=1;}" =
      .parsedError := by kernel_rfl

theorem optional_group_lhs :
    observe "function go(){let o={};(o?.x)=1;}" =
      .parsedError := by kernel_rfl

theorem optional_update :
    observe "function go(){let o={};o?.x++;}" =
      .parsedError := by kernel_rfl

theorem optional_prefix :
    observe "function go(){let o={};++o?.x;}" =
      .parsedError := by kernel_rfl

theorem optional_modify :
    observe "function go(){let o={};o?.x??=1;}" =
      .parsedError := by kernel_rfl

theorem optional_modify_index :
    observe "function go(){let o={};o?.['x']+=1;}" =
      .parsedError := by kernel_rfl

theorem optional_after_update :
    observe "function go(){let o={};return o++?.x;}" =
      .parsedError := by kernel_rfl

theorem optional_new :
    observe "function go(){let o={};return new o?.ctor();}" =
      .parsedError := by kernel_rfl

theorem optional_new_direct :
    observe "function go(){const F=function(){};return new F?.();}" =
      .parsedError := by kernel_rfl

theorem optional_super :
    observe "function go(){class A{f(){return super?.x;}}}" =
      .parsedError := by kernel_rfl

theorem optional_private_delete :
    observe "function go(){class A{#x;f(){return delete this?.#x;}}}" =
      .parsedError := by kernel_rfl

theorem optional_private_missing :
    observe "function go(){class A{f(){return null?.#x;}}}" =
      .parsedError := by kernel_rfl

theorem optional_no_name :
    observe "function go(){return null?.;}" =
      .parsedError := by kernel_rfl

theorem optional_double_dot :
    observe "function go(){return null?..x;}" =
      .parsedError := by kernel_rfl

theorem optional_space :
    observe "function go(){return null? .x:0;}" =
      .parsedError := by kernel_rfl

theorem optional_no_bracket :
    observe "function go(){return null?.[];}" =
      .parsedError := by kernel_rfl

theorem optional_bad_args :
    observe "function go(){return null?.(,);}" =
      .parsedError := by kernel_rfl

theorem optional_dot_arg :
    observe "function go(){return null?.x.();}" =
      .parsedError := by kernel_rfl

theorem optional_dot_bracket :
    observe "function go(){return null?.x.['name'];}" =
      .parsedError := by kernel_rfl

theorem optional_num :
    observe "function go(){return null?.0;}" =
      .parsedError := by kernel_rfl

theorem optional_private_group_delete :
    observe "function go(){class A{#x;f(){return delete (this?.#x);}}}" =
      .parsedError := by kernel_rfl

end JsProof.Flow.ChainDeleteTests

#print axioms JsProof.Flow.ChainDeleteTests.del_short
#print axioms JsProof.Flow.ChainDeleteTests.del_deep
#print axioms JsProof.Flow.ChainDeleteTests.del_live
#print axioms JsProof.Flow.ChainDeleteTests.del_index
#print axioms JsProof.Flow.ChainDeleteTests.del_getter
#print axioms JsProof.Flow.ChainDeleteTests.del_child
#print axioms JsProof.Flow.ChainDeleteTests.del_call
#print axioms JsProof.Flow.ChainDeleteTests.del_private_base
#print axioms JsProof.Flow.ChainDeleteTests.del_fixed
#print axioms JsProof.Flow.ChainDeleteTests.del_trap
#print axioms JsProof.Flow.ChainDeleteTests.del_grouped
#print axioms JsProof.Flow.ChainDeleteTests.group_assignment
#print axioms JsProof.Flow.ChainDeleteTests.group_update
#print axioms JsProof.Flow.ChainDeleteTests.optional_lhs
#print axioms JsProof.Flow.ChainDeleteTests.optional_tail_lhs
#print axioms JsProof.Flow.ChainDeleteTests.optional_group_lhs
#print axioms JsProof.Flow.ChainDeleteTests.optional_update
#print axioms JsProof.Flow.ChainDeleteTests.optional_prefix
#print axioms JsProof.Flow.ChainDeleteTests.optional_modify
#print axioms JsProof.Flow.ChainDeleteTests.optional_modify_index
#print axioms JsProof.Flow.ChainDeleteTests.optional_after_update
#print axioms JsProof.Flow.ChainDeleteTests.optional_new
#print axioms JsProof.Flow.ChainDeleteTests.optional_new_direct
#print axioms JsProof.Flow.ChainDeleteTests.optional_super
#print axioms JsProof.Flow.ChainDeleteTests.optional_private_delete
#print axioms JsProof.Flow.ChainDeleteTests.optional_private_missing
#print axioms JsProof.Flow.ChainDeleteTests.optional_no_name
#print axioms JsProof.Flow.ChainDeleteTests.optional_double_dot
#print axioms JsProof.Flow.ChainDeleteTests.optional_space
#print axioms JsProof.Flow.ChainDeleteTests.optional_no_bracket
#print axioms JsProof.Flow.ChainDeleteTests.optional_bad_args
#print axioms JsProof.Flow.ChainDeleteTests.optional_dot_arg
#print axioms JsProof.Flow.ChainDeleteTests.optional_dot_bracket
#print axioms JsProof.Flow.ChainDeleteTests.optional_num
#print axioms JsProof.Flow.ChainDeleteTests.optional_private_group_delete
