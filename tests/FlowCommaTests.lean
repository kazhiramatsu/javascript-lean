import FlowSpecs
import Test262Reflexivity

/-! Expression lists, separators, precedence, and invalid assignment targets. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.CommaTests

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

theorem comma_flat :
    observe "function go(){let n=0;return n++, n+=3, n===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_order :
    observe "function go(){let s='';const f=x=>s+=x;return (f('a'),f('b'),f('c'))==='abc'&&s==='abc'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_test :
    observe "function go(){let n=0;if(n++,false,n===1)return true;return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_branch :
    observe "function go(){let n=0;return false?n++:n+=2,n===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_assignment :
    observe "function go(){let n=0;let m=1;n=m+=2,m=8;return n===3&&m===8}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_nested :
    observe "function go(){let n=0;return (n++, (n+=3,n*=2),n)===8}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_argument :
    observe "function go(){const f=(x,y)=>x===2&&y===3;return f((1,2),3)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_arrow_group :
    observe "function go(){return ((x,y)=>x+y)((0,1),2)===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_arrow_body :
    observe "function go(){let n=0;const f=x=>(n++,x+1);return f(3)===4&&n===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_arrow_first :
    observe "function go(){let n=2;return (x=>x+1,n++)===2&&n===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_array :
    observe "function go(){const a=[1,(2,3),4];return a.length===3&&a[1]===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_index :
    observe "function go(){let n=0;const x={p:5};x[n++,'p']+=2;return n===1&&x.p===7}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_key :
    observe "function go(){let n=0;const x={[(n++,'k')]:(n++,n)};return n===2&&x.k===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_for :
    observe "function go(){let i=9;let j=1;for(i=0,j=0;(j++,i<3);i++,j+=2){}return j===10}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_while :
    observe "function go(){let i=0;let j=0;while(i++,j<3)j++;return i===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_and :
    observe "function go(){let n=0;return (false&&n++,null??4)===4&&n===0}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_null_or :
    observe "function go(){return (1??2,false||3)===3}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_initializer :
    observe "function go(){let x=(1,2);return x===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_name :
    observe "function go(){const f=(42,()=>1);return f.name===''}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem comma_assign_bad :
    observe "function go(){let n=0;(n,n)=5}" =
      .parsedError := by kernel_rfl

theorem comma_update_bad :
    observe "function go(){let n=0;(n,n)++}" =
      .parsedError := by kernel_rfl

theorem comma_cond_bad :
    observe "function go(){let x=0;return true?x,x:0}" =
      .parsedError := by kernel_rfl

theorem comma_prop_bad :
    observe "function go(){return {[1,2]:true}}" =
      .parsedError := by kernel_rfl

theorem comma_paren_bad :
    observe "function go(){return (1,)}" =
      .parsedError := by kernel_rfl

theorem comma_array_bad :
    observe "function go(){return [1,(,2)]}" =
      .parsedError := by kernel_rfl

theorem comma_begin_bad :
    observe "function go(){return ,2}" =
      .parsedError := by kernel_rfl

theorem comma_tail_bad :
    observe "function go(){return 1,}" =
      .parsedError := by kernel_rfl

end JsProof.Flow.CommaTests

#print axioms JsProof.Flow.CommaTests.comma_flat
#print axioms JsProof.Flow.CommaTests.comma_order
#print axioms JsProof.Flow.CommaTests.comma_test
#print axioms JsProof.Flow.CommaTests.comma_branch
#print axioms JsProof.Flow.CommaTests.comma_assignment
#print axioms JsProof.Flow.CommaTests.comma_nested
#print axioms JsProof.Flow.CommaTests.comma_argument
#print axioms JsProof.Flow.CommaTests.comma_arrow_group
#print axioms JsProof.Flow.CommaTests.comma_arrow_body
#print axioms JsProof.Flow.CommaTests.comma_arrow_first
#print axioms JsProof.Flow.CommaTests.comma_array
#print axioms JsProof.Flow.CommaTests.comma_index
#print axioms JsProof.Flow.CommaTests.comma_key
#print axioms JsProof.Flow.CommaTests.comma_for
#print axioms JsProof.Flow.CommaTests.comma_while
#print axioms JsProof.Flow.CommaTests.comma_and
#print axioms JsProof.Flow.CommaTests.comma_null_or
#print axioms JsProof.Flow.CommaTests.comma_initializer
#print axioms JsProof.Flow.CommaTests.comma_name
#print axioms JsProof.Flow.CommaTests.comma_assign_bad
#print axioms JsProof.Flow.CommaTests.comma_update_bad
#print axioms JsProof.Flow.CommaTests.comma_cond_bad
#print axioms JsProof.Flow.CommaTests.comma_prop_bad
#print axioms JsProof.Flow.CommaTests.comma_paren_bad
#print axioms JsProof.Flow.CommaTests.comma_array_bad
#print axioms JsProof.Flow.CommaTests.comma_begin_bad
#print axioms JsProof.Flow.CommaTests.comma_tail_bad
