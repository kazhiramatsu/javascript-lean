import FlowSpecs
import Lean.Elab.Term
import Test262Reflexivity

/-! Keep the parser's reduction cache separate from the execution
cache. A proposed AST must pass its own kernel equality to the
source. The second equality checks the entire execution. -/
set_option maxHeartbeats 64000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ProxyAssignTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def replay (m : Module) : Observation :=
  match execute m 2100 "go" [] with
  | .done out _ => .done out
  | .blocked reason => .blocked reason
  | .exhausted => .exhausted

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => replay m

private theorem checked {src : String} {m : Module} {out : Observation}
    (parsed : parse src = .ok m) (ran : replay m = out) : observe src = out := by
  rw [observe,parsed]
  exact ran

elab "assignmentInput% " s:str : term => do
  match parse s.getString with
  | .ok m => return Lean.toExpr m
  | .error e => throwError "{e.code} {e.message}"

open Lean.Elab.Tactic in
elab "kernel_staged" : tactic => withMainContext do
  let some (_,lhs,_) := (← getMainTarget).eq? | throwError "expected equality"
  let .lit (.strVal source) := lhs.appArg! | throwError "expected source literal"
  let text := Lean.Syntax.mkStrLit source
  evalTactic (← `(tactic| exact checked (m := assignmentInput% $text) (by kernel_rfl) (by kernel_rfl)))

theorem assign_read :
    observe "function go(){const p=new Proxy({a:5,b:6},{ownKeys(){return ['b','a']},get(t,k){return t[k]+1}});const y=Object.assign({},p);return y.a===6&&y.b===7&&Reflect.ownKeys(y)[0]==='b'}" =
      .done (.ok (flag true)) := by kernel_staged

theorem assign_order :
    observe "function go(){let s='';const p=new Proxy({a:1,b:2},{ownKeys(t){s=s+'k';return Reflect.ownKeys(t)},getOwnPropertyDescriptor(t,k){s=s+'d'+k;return Reflect.getOwnPropertyDescriptor(t,k)},get(t,k){s=s+'g'+k;return t[k]}});const q=new Proxy({},{set(t,k,v){s=s+'s'+k;return true}});return Object.assign(q,p)===q&&s==='kdagasadbgbsb'}" =
      .done (.ok (flag true)) := by kernel_staged

theorem assign_abrupt :
    observe "function go(){const t={};const p=new Proxy(t,{set(t,k,v){if(k==='b')return false;t[k]=v;return true}});try{Object.assign(p,{a:1,b:2,c:3})}catch{return t.a===1&&!('b'in t)&&!('c'in t)}return false}" =
      .done (.ok (flag true)) := by kernel_staged

theorem assign_snapshot :
    observe "function go(){const t={a:1,b:2};const p=new Proxy(t,{get(t,k){t.c=4;delete t.b;return t[k]}});const v=Object.assign({},p);return v.a===1&&!('b'in v)&&!('c'in v)}" =
      .done (.ok (flag true)) := by kernel_staged

theorem assign_virtual :
    observe "function go(){const p=new Proxy({},{ownKeys(){return ['v','q']},getOwnPropertyDescriptor(t,k){return {enumerable:k==='v',configurable:true}},get(t,k){if(k==='q')throw 5;return 9}});const v=Object.assign({},p);return v.v===9&&!('q'in v)}" =
      .done (.ok (flag true)) := by kernel_staged

end JsProof.Flow.ProxyAssignTests

#print axioms JsProof.Flow.ProxyAssignTests.assign_read
#print axioms JsProof.Flow.ProxyAssignTests.assign_order
#print axioms JsProof.Flow.ProxyAssignTests.assign_abrupt
#print axioms JsProof.Flow.ProxyAssignTests.assign_snapshot
#print axioms JsProof.Flow.ProxyAssignTests.assign_virtual
