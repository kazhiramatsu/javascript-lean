import Test262IteratorGuestHelper
import Test262Reflexivity
import Lean.Elab.Term

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000

namespace JsProof.Test262.IteratorGuestHelper.Wrong

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some p => some (check p)
    | none => none
  | .error _ => none

private abbrev Snapshot := Runtime.Tokens × Program

-- Keep all proposals private and prove the source, program and result independently.
elab "borrowedHelperWrong%" src:ident : term => do
  let id ← Lean.realizeGlobalConstNoOverload src
  let .defnInfo info ← Lean.getConstInfo id | throwError "expected a source definition"
  let .lit (.strVal s) := info.value | throwError "expected a string literal"
  let .ok ts := lexAll s | throwError "unsupported guest helper tokens"
  let some p := parse ts | throwError "unsupported guest helper script"
  return Lean.ShareCommon.shareCommon (Lean.toExpr (ts,p))

private theorem via {s : String} {ok : Bool} (x : Snapshot)
    (lexed : lexAll s = .ok x.1) (body : parse x.1 = some x.2)
    (result : check x.2 = ok) : checked s = some ok := by
  rw [checked,lexed]
  dsimp only
  rw [body]
  exact congrArg some result

private def source_early_closed := r#"class Boom extends Error{} class Reader extends Iterator{next(){return {done:false,value:7};}closed=false;return(value){this.closed=true;return {done:true,value};}}function inspect({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(Array.isArray(value)?value[1]:value,expectedValue);}const remote=$262.createRealm().global;const grid=[['map',n=>n]];for(const [method,arg] of grid){const {next:step}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);inspect(step.call(target),false,7);}for(const [method,arg] of grid){const {return:stop}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);assert.sameValue(source.closed,true);inspect(stop.call(target),true,undefined);assert.sameValue(source.closed,true);}"#
private def proposal_early_closed : Snapshot := borrowedHelperWrong% source_early_closed
theorem early_closed : checked source_early_closed = some false := by
  apply via proposal_early_closed
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl

private def source_unclosed := r#"class Boom extends Error{} class Reader extends Iterator{next(){return {done:false,value:7};}closed=false;return(value){this.closed=true;return {done:true,value};}}function inspect({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(Array.isArray(value)?value[1]:value,expectedValue);}const remote=$262.createRealm().global;const grid=[['map',n=>n]];for(const [method,arg] of grid){const {next:step}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);inspect(step.call(target),false,7);}for(const [method,arg] of grid){const {return:stop}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);assert.sameValue(source.closed,false);inspect(stop.call(target),true,undefined);assert.sameValue(source.closed,false);}"#
private def proposal_unclosed : Snapshot := borrowedHelperWrong% source_unclosed
theorem unclosed : checked source_unclosed = some false := by
  apply via proposal_unclosed
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl

private def source_outer_value := r#"class Boom extends Error{} class Reader extends Iterator{next(){return {done:false,value:7};}closed=false;return(value){this.closed=true;return {done:true,value};}}function inspect({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(Array.isArray(value)?value[1]:value,expectedValue);}const remote=$262.createRealm().global;const grid=[['map',n=>n]];for(const [method,arg] of grid){const {next:step}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);inspect(step.call(target),false,7);}for(const [method,arg] of grid){const {return:stop}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);assert.sameValue(source.closed,false);inspect(stop.call(target),true,7);assert.sameValue(source.closed,true);}"#
private def proposal_outer_value : Snapshot := borrowedHelperWrong% source_outer_value
theorem outer_value : checked source_outer_value = some false := by
  apply via proposal_outer_value
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl

private def source_next_done := r#"class Boom extends Error{} class Reader extends Iterator{next(){return {done:false,value:7};}closed=false;return(value){this.closed=true;return {done:true,value};}}function inspect({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(Array.isArray(value)?value[1]:value,expectedValue);}const remote=$262.createRealm().global;const grid=[['map',n=>n]];for(const [method,arg] of grid){const {next:step}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);inspect(step.call(target),true,7);}for(const [method,arg] of grid){const {return:stop}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);assert.sameValue(source.closed,false);inspect(stop.call(target),true,undefined);assert.sameValue(source.closed,true);}"#
private def proposal_next_done : Snapshot := borrowedHelperWrong% source_next_done
theorem next_done : checked source_next_done = some false := by
  apply via proposal_next_done
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl

#print axioms JsProof.Test262.IteratorGuestHelper.Wrong.early_closed
#print axioms JsProof.Test262.IteratorGuestHelper.Wrong.unclosed
#print axioms JsProof.Test262.IteratorGuestHelper.Wrong.outer_value
#print axioms JsProof.Test262.IteratorGuestHelper.Wrong.next_done

end JsProof.Test262.IteratorGuestHelper.Wrong
