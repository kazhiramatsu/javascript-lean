import Test262IteratorGuestHelper
import Test262Reflexivity
import Lean.Elab.Term

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000

namespace JsProof.Test262.IteratorGuestHelper.Ordinary

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some p => some (check p)
    | none => none
  | .error _ => none

private abbrev Snapshot := Runtime.Tokens × Program

-- Keep all proposals private and prove the source, program and result independently.
elab "borrowedHelperOrdinary%" src:ident : term => do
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

private def source_normal_call := r#"class Boom extends Error{} class Reader extends Iterator{next(){return {done:false,value:7};}closed=false;return(value){this.closed=true;return {done:true,value};}}function inspect({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(Array.isArray(value)?value[1]:value,expectedValue);}const remote=$262.createRealm().global;const grid=[['map',n=>n]];for(const [method,arg] of grid){const {next:step}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);inspect(step.call(target),false,7);}for(const [method,arg] of grid){const {return:stop}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);assert.sameValue(source.closed,false);inspect(stop.call(target),true,undefined);assert.sameValue(source.closed,true);}"#
private def proposal_normal_call : Snapshot := borrowedHelperOrdinary% source_normal_call
theorem normal_call : checked source_normal_call = some true := by
  apply via proposal_normal_call
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl

private def source_flag_reverse := r#"class Boom extends Error{} class Reader extends Iterator{next(){return {done:false,value:4};}closed=true;return(value){this.closed=false;return {done:true,value};}}function inspect({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(Array.isArray(value)?value[1]:value,expectedValue);}const remote=$262.createRealm().global;const grid=[['take',Infinity]];for(const [method,arg] of grid){const {next:step}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);inspect(step.call(target),false,4);}for(const [method,arg] of grid){const {return:stop}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);assert.sameValue(source.closed,true);inspect(stop.call(target),true,undefined);assert.sameValue(source.closed,false);}"#
private def proposal_flag_reverse : Snapshot := borrowedHelperOrdinary% source_flag_reverse
theorem flag_reverse : checked source_flag_reverse = some true := by
  apply via proposal_flag_reverse
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl

private def source_wrapped_null := r#"class Boom extends Error{} class Reader extends Iterator{next(){return {done:false,value:null};}closed=false;return(value){this.closed=true;return {done:true,value};}}function inspect({done,value},expectedDone,expectedValue){assert.sameValue(done,expectedDone);assert.sameValue(Array.isArray(value)?value[1]:value,expectedValue);}const remote=$262.createRealm().global;const grid=[['flatMap',elem=>[elem]]];for(const [method,arg] of grid){const {next:step}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);inspect(step.call(target),false,null);}for(const [method,arg] of grid){const {return:stop}=Object.getPrototypeOf(new remote.Array().values()[method](arg));const source=new Reader();const target=source[method](arg);assert.sameValue(source.closed,false);inspect(stop.call(target),true,undefined);assert.sameValue(source.closed,true);}"#
private def proposal_wrapped_null : Snapshot := borrowedHelperOrdinary% source_wrapped_null
theorem wrapped_null : checked source_wrapped_null = some true := by
  apply via proposal_wrapped_null
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl

#print axioms JsProof.Test262.IteratorGuestHelper.Ordinary.normal_call
#print axioms JsProof.Test262.IteratorGuestHelper.Ordinary.flag_reverse
#print axioms JsProof.Test262.IteratorGuestHelper.Ordinary.wrapped_null

end JsProof.Test262.IteratorGuestHelper.Ordinary
