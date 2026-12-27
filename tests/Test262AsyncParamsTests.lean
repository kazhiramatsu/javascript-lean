import Test262Reflexivity
import Test262AsyncParams
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AsyncParams.Tests


private abbrev Summary := Bool × String × List String × Nat × Bool

private def summary (p : Program) (e : Evaluation) (ok : Bool) (event : String) : Summary :=
  (ok,event,e.bound.world.writes,(p.stage e.bound).count,(p.stage e.bound).entered)

private def signals (p : Program) (e : Evaluation) : Option String := do
  match completed p e with
  | .thrown .reference => return "escaped-reference"
  | .thrown .test => return "escaped-test"
  | .returnedGenerator => none
  | .promise n =>
    if !observed p e then return "sync-test"
    let some l := listener p.observation | none
    let start ← launch n l
    let steps := plan n l (countOK p e)
    let last ← AsyncDelegate.execute start steps
    guard (AsyncDelegate.clean last)
    match steps.filterMap notification with
    | [.scalar .undef] => return "done"
    | [.testError _] => return "report-test"
    | [.object 6] => return "report-reference"
    | [.testError _,.scalar .undef] => return "double"
    | _ => none

private def verdict (src : String) : Option Summary := do
  let .ok ts := lexAll src | none
  match parse ts,AsyncParamThrow.parse ts with
  | some p,none =>
    let e ← evaluate p
    return summary p e p.check (← signals p e)
  | none,some q =>
    let e ← evaluate q.model
    return summary q.model e q.check (if q.check then "throws" else "sync-test")
  | some _,some _ => return (false,"ambiguous",[],0,false)
  | none,none => none

private def src_twice := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=c+=1,q=z){assert.sameValue(x,1);assert.sameValue(z,2);assert.sameValue(q,2);callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);assert.sameValue(c,2);assert.sameValue(ref.length,0);"
theorem twice : verdict src_twice = some (true,"done",["c","c"],1,true) := by kernel_rfl

private def src_prior_binding := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=x){assert.sameValue(x,1);assert.sameValue(z,1);callCount=callCount+1;}ref(undefined).then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem prior_binding : verdict src_prior_binding = some (true,"done",["c"],1,true) := by kernel_rfl

private def src_unused_default := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=d+=1){assert.sameValue(x,false);assert.sameValue(z,NaN);callCount=callCount+1;}ref(false,NaN).then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem unused_default : verdict src_unused_default = some (true,"done",[],1,true) := by kernel_rfl

private def src_void_and_hole := "var c=0;var d=0;var y=0;var callCount=0;async function* ref(x,z=c+=1,q=d+=1,){assert.sameValue(x,undefined);assert.sameValue(z,1);assert.sameValue(q,1);callCount=callCount+1;}ref(undefined,void 0).next().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);assert.sameValue(ref.length,1);"
theorem void_and_hole : verdict src_void_and_hole = some (true,"done",["c","d"],1,true) := by kernel_rfl

private def src_async_tdz := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,y=y,z=d+=1){callCount=callCount+1;}ref().then(_=>{throw new Test262Error('unexpected');},error=>assert.sameValue(error.constructor,ReferenceError)).then(()=>{assert.sameValue(callCount,0);},$DONE).then($DONE,$DONE);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem async_tdz : verdict src_async_tdz = some (true,"done",["c"],0,false) := by kernel_rfl

private def src_later_tdz := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=y,y=d+=1){callCount=callCount+1;}ref().then(_=>{throw new Test262Error('unexpected');},error=>assert.sameValue(error.constructor,ReferenceError)).then(()=>{assert.sameValue(callCount,0);},$DONE).then($DONE,$DONE);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem later_tdz : verdict src_later_tdz = some (true,"done",["c"],0,false) := by kernel_rfl

private def src_async_iife := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,y=(function(){throw new Test262Error();}()),z=d+=1){callCount=callCount+1;}ref().then(_=>{throw new Test262Error('unexpected');},error=>assert.sameValue(error.constructor,Test262Error)).then(()=>{assert.sameValue(callCount,0);},$DONE).then($DONE,$DONE);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem async_iife : verdict src_async_iife = some (true,"done",["c"],0,false) := by kernel_rfl

private def src_sync_tdz := "var c=0;var d=0;var y=0;var callCount=0;async function* ref(x=c+=1,y=y,z=d+=1){callCount=callCount+1;}assert.throws(ReferenceError,function(){ref();});assert.sameValue(callCount,0);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem sync_tdz : verdict src_sync_tdz = some (true,"throws",["c"],0,false) := by kernel_rfl

private def src_sync_iife := "var c=0;var d=0;var y=0;var callCount=0;async function* ref(x=c+=1,y=(function(){throw new Test262Error();}()),z=d+=1){callCount=callCount+1;}assert.throws(Test262Error,function(){ref();});assert.sameValue(callCount,0);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem sync_iife : verdict src_sync_iife = some (true,"throws",["c"],0,false) := by kernel_rfl

private def src_body_rejected := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=x){assert.sameValue(x,0);callCount=callCount+1;}ref().then(_=>{throw new Test262Error('unexpected');},error=>assert.sameValue(error.constructor,Test262Error)).then(()=>{assert.sameValue(callCount,0);},$DONE).then($DONE,$DONE);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem body_rejected : verdict src_body_rejected = some (true,"done",["c"],0,true) := by kernel_rfl

private def src_body_failed := "var c=0;var d=0;var y=0;var callCount=0;async function* ref(x=c+=1,z=x){assert.sameValue(x,0);callCount=callCount+1;}ref().next().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem body_failed : verdict src_body_failed = some (false,"report-test",["c"],0,true) := by kernel_rfl

private def src_tdz_wrong_ctor := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,y=y,z=d+=1){callCount=callCount+1;}ref().then(_=>{throw new Test262Error('unexpected');},error=>assert.sameValue(error.constructor,Test262Error)).then(()=>{assert.sameValue(callCount,0);},$DONE).then($DONE,$DONE);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem tdz_wrong_ctor : verdict src_tdz_wrong_ctor = some (false,"double",["c"],0,false) := by kernel_rfl

private def src_fulfilled_wrong_branch := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=x){assert.sameValue(x,1);callCount=callCount+1;}ref().then(_=>{throw new Test262Error('unexpected');},error=>assert.sameValue(error.constructor,ReferenceError)).then(()=>{assert.sameValue(callCount,0);},$DONE).then($DONE,$DONE);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem fulfilled_wrong_branch : verdict src_fulfilled_wrong_branch = some (false,"double",["c"],1,true) := by kernel_rfl

private def src_count_mismatch := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=x){assert.sameValue(x,1);callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,0);}).then($DONE,$DONE);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem count_mismatch : verdict src_count_mismatch = some (false,"report-test",["c"],1,true) := by kernel_rfl

private def src_uncaught_reference := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=y,y=d+=1){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);assert.sameValue(c,1);assert.sameValue(d,0);"
theorem uncaught_reference : verdict src_uncaught_reference = some (false,"report-reference",["c"],0,false) := by kernel_rfl

private def src_request_after_throw := "var c=0;var d=0;var y=0;var callCount=0;async function* ref(x=c+=1,z=y,y=d+=1){callCount=callCount+1;}ref().next().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem request_after_throw : verdict src_request_after_throw = some (false,"escaped-reference",["c"],0,false) := by kernel_rfl

private def src_unstarted := "var c=0;var d=0;var y=0;var callCount=0;async function* ref(x=c+=1,z=x){assert.sameValue(x,0);callCount=callCount+1;}assert.throws(ReferenceError,function(){ref();});assert.sameValue(callCount,0);"
theorem unstarted : verdict src_unstarted = some (false,"sync-test",["c"],0,false) := by kernel_rfl

private def src_wrong_sync_ctor := "var c=0;var d=0;var y=0;var callCount=0;async function* ref(x=c+=1,y=y,z=d+=1){callCount=callCount+1;}assert.throws(Test262Error,function(){ref();});assert.sameValue(callCount,0);"
theorem wrong_sync_ctor : verdict src_wrong_sync_ctor = some (false,"sync-test",["c"],0,false) := by kernel_rfl

private def src_wrong_length := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=c+=1,q=z){assert.sameValue(x,1);assert.sameValue(z,2);assert.sameValue(q,2);callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);assert.sameValue(c,2);assert.sameValue(ref.length,2);"
theorem wrong_length : verdict src_wrong_length = some (false,"sync-test",["c","c"],1,true) := by kernel_rfl

private def src_wrong_effect := "var c=0;var d=0;var y=0;var callCount=0;async function* ref(x=c+=1,y=y,z=d+=1){callCount=callCount+1;}assert.throws(ReferenceError,function(){ref();});assert.sameValue(callCount,0);assert.sameValue(d,1);"
theorem wrong_effect : verdict src_wrong_effect = some (false,"sync-test",["c"],0,false) := by kernel_rfl

private def src_no_next := "var c=0;var d=0;var y=0;var callCount=0;async function* ref(x=c+=1,z=x){assert.sameValue(x,1);callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem no_next : verdict src_no_next = none := by kernel_rfl

private def src_invalid_next := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=x){assert.sameValue(x,1);callCount=callCount+1;}ref().next().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem invalid_next : verdict src_invalid_next = none := by kernel_rfl

private def src_wrong_harness := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,y=y,z=d+=1){callCount=callCount+1;}assert.throws(ReferenceError,function(){ref();});assert.sameValue(callCount,0);"
theorem wrong_harness : verdict src_wrong_harness = none := by kernel_rfl

private def src_shadow_increment := "var c=0;var d=0;var y=0;var callCount=0;async function ref(c,x=c+=1){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem shadow_increment : verdict src_shadow_increment = none := by kernel_rfl

private def src_later_shadow := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,c){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem later_shadow : verdict src_later_shadow = none := by kernel_rfl

private def src_unknown := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=missing){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem unknown : verdict src_unknown = none := by kernel_rfl

private def src_missing_actual := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x){callCount=callCount+1;}ref(missing).then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem missing_actual : verdict src_missing_actual = none := by kernel_rfl

private def src_duplicate := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x,x){callCount=callCount+1;}ref(3,4).then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem duplicate : verdict src_duplicate = none := by kernel_rfl

private def src_forbidden_assert := "var c=0;var d=0;var y=0;var callCount=0;async function ref(assert){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem forbidden_assert : verdict src_forbidden_assert = none := by kernel_rfl

private def src_forbidden_eval := "var c=0;var d=0;var y=0;var callCount=0;async function ref(eval){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem forbidden_eval : verdict src_forbidden_eval = none := by kernel_rfl

private def src_forbidden_arguments := "var c=0;var d=0;var y=0;var callCount=0;async function ref(arguments){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem forbidden_arguments : verdict src_forbidden_arguments = none := by kernel_rfl

private def src_forbidden_call_count := "var c=0;var d=0;var y=0;var callCount=0;async function ref(callCount){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem forbidden_call_count : verdict src_forbidden_call_count = none := by kernel_rfl

private def src_forbidden_class := "var c=0;var d=0;var y=0;var callCount=0;async function ref(C){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem forbidden_class : verdict src_forbidden_class = none := by kernel_rfl

private def src_forbidden_outer := "var assert=0;var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=c+=1,q=z){assert.sameValue(x,1);assert.sameValue(z,2);assert.sameValue(q,2);callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);assert.sameValue(c,2);assert.sameValue(ref.length,0);"
theorem forbidden_outer : verdict src_forbidden_outer = none := by kernel_rfl

private def src_no_asi := "var c=0;var d=0;var y=0;var callCount=0;var ref=async function(x){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem no_asi : verdict src_no_asi = none := by kernel_rfl

private def src_newline_async := "var c=0;var d=0;var y=0;var callCount=0;async\nfunction ref(x=c+=1,z=c+=1,q=z){assert.sameValue(x,1);assert.sameValue(z,2);assert.sameValue(q,2);callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);assert.sameValue(c,2);assert.sameValue(ref.length,0);"
theorem newline_async : verdict src_newline_async = none := by kernel_rfl

private def src_newline_arrow := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=c+=1,q=z){assert.sameValue(x,1);assert.sameValue(z,2);assert.sameValue(q,2);callCount=callCount+1;}ref().then(()\n=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);assert.sameValue(c,2);assert.sameValue(ref.length,0);"
theorem newline_arrow : verdict src_newline_arrow = none := by kernel_rfl

private def src_newline_throw := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,y=(function(){throw\nnew Test262Error();}()),z=d+=1){callCount=callCount+1;}ref().then(_=>{throw new Test262Error('unexpected');},error=>assert.sameValue(error.constructor,ReferenceError)).then(()=>{assert.sameValue(callCount,0);},$DONE).then($DONE,$DONE);"
theorem newline_throw : verdict src_newline_throw = none := by kernel_rfl

private def src_unrepresentable_count := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,9007199254740993);}).then($DONE,$DONE);"
theorem unrepresentable_count : verdict src_unrepresentable_count = none := by kernel_rfl

private def src_extra_token := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x=c+=1,z=c+=1,q=z){assert.sameValue(x,1);assert.sameValue(z,2);assert.sameValue(q,2);callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);assert.sameValue(c,2);assert.sameValue(ref.length,0);x;"
theorem extra_token : verdict src_extra_token = none := by kernel_rfl

private def src_unknown_spread := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x){callCount=callCount+1;}ref(...[]).then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem unknown_spread : verdict src_unknown_spread = none := by kernel_rfl

private def src_argument_hole := "var c=0;var d=0;var y=0;var callCount=0;async function ref(x,z){callCount=callCount+1;}ref(1,,2).then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem argument_hole : verdict src_argument_hole = none := by kernel_rfl

private def src_comma_only := "var c=0;var d=0;var y=0;var callCount=0;async function ref(,){callCount=callCount+1;}ref().then(()=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem comma_only : verdict src_comma_only = none := by kernel_rfl

end JsProof.Test262.AsyncParams.Tests

#print axioms JsProof.Test262.AsyncParams.Tokens
#print axioms JsProof.Test262.AsyncParams.Reader
#print axioms JsProof.Test262.AsyncParams.lexAll
#print axioms JsProof.Test262.AsyncParams.Global
#print axioms JsProof.Test262.AsyncParams.Globals
#print axioms JsProof.Test262.AsyncParams.Term
#print axioms JsProof.Test262.AsyncParams.Default
#print axioms JsProof.Test262.AsyncParams.Param
#print axioms JsProof.Test262.AsyncParams.Check
#print axioms JsProof.Test262.AsyncParams.Definition
#print axioms JsProof.Test262.AsyncParams.Placement
#print axioms JsProof.Test262.AsyncParams.Form
#print axioms JsProof.Test262.AsyncParams.Fault
#print axioms JsProof.Test262.AsyncParams.Observation
#print axioms JsProof.Test262.AsyncParams.Target
#print axioms JsProof.Test262.AsyncParams.Program
#print axioms JsProof.Test262.AsyncParams.Program.isAsync
#print axioms JsProof.Test262.AsyncParams.Program.globals
#print axioms JsProof.Test262.AsyncParams.globalAt
#print axioms JsProof.Test262.AsyncParams.object_reassigned
#print axioms JsProof.Test262.AsyncParams.Definition.names
#print axioms JsProof.Test262.AsyncParams.arity
#print axioms JsProof.Test262.AsyncParams.arity_le
#print axioms JsProof.Test262.AsyncParams.arity_default
#print axioms JsProof.Test262.AsyncParams.Read.available
#print axioms JsProof.Test262.AsyncParams.Read.identifier
#print axioms JsProof.Test262.AsyncParams.Read.globals
#print axioms JsProof.Test262.AsyncParams.Read.term
#print axioms JsProof.Test262.AsyncParams.Read.throwing
#print axioms JsProof.Test262.AsyncParams.Read.fallback
#print axioms JsProof.Test262.AsyncParams.Read.param
#print axioms JsProof.Test262.AsyncParams.Read.series
#print axioms JsProof.Test262.AsyncParams.Read.args
#print axioms JsProof.Test262.AsyncParams.Read.checks
#print axioms JsProof.Test262.AsyncParams.Read.signature
#print axioms JsProof.Test262.AsyncParams.Read.Site
#print axioms JsProof.Test262.AsyncParams.Read.callableName
#print axioms JsProof.Test262.AsyncParams.Read.direct
#print axioms JsProof.Test262.AsyncParams.Read.declaration
#print axioms JsProof.Test262.AsyncParams.Read.expression
#print axioms JsProof.Test262.AsyncParams.Read.method
#print axioms JsProof.Test262.AsyncParams.Read.extract
#print axioms JsProof.Test262.AsyncParams.Read.object
#print axioms JsProof.Test262.AsyncParams.Read.classBody
#print axioms JsProof.Test262.AsyncParams.Read.site
#print axioms JsProof.Test262.AsyncParams.Read.fault
#print axioms JsProof.Test262.AsyncParams.Read.invoke
#print axioms JsProof.Test262.AsyncParams.Read.throws
#print axioms JsProof.Test262.AsyncParams.Read.countObserver
#print axioms JsProof.Test262.AsyncParams.Read.observe
#print axioms JsProof.Test262.AsyncParams.Read.effect
#print axioms JsProof.Test262.AsyncParams.Read.trailing
#print axioms JsProof.Test262.AsyncParams.Read.script
#print axioms JsProof.Test262.AsyncParams.Scope
#print axioms JsProof.Test262.AsyncParams.Scope.visible
#print axioms JsProof.Test262.AsyncParams.Scope.readable
#print axioms JsProof.Test262.AsyncParams.Scope.counter
#print axioms JsProof.Test262.AsyncParams.Scope.admits
#print axioms JsProof.Test262.AsyncParams.Program.outer
#print axioms JsProof.Test262.AsyncParams.Program.inside
#print axioms JsProof.Test262.AsyncParams.Program.bounds
#print axioms JsProof.Test262.AsyncParams.Program.valid
#print axioms JsProof.Test262.AsyncParams.readProgram
#print axioms JsProof.Test262.AsyncParams.readProgram_iff
#print axioms JsProof.Test262.AsyncParams.valid_bounds
#print axioms JsProof.Test262.AsyncParams.valid_names
#print axioms JsProof.Test262.AsyncParams.shadowed_increment
#print axioms JsProof.Test262.AsyncParams.Bindings
#print axioms JsProof.Test262.AsyncParams.Result
#print axioms JsProof.Test262.AsyncParams.World
#print axioms JsProof.Test262.AsyncParams.number
#print axioms JsProof.Test262.AsyncParams.hits
#print axioms JsProof.Test262.AsyncParams.hits_snoc
#print axioms JsProof.Test262.AsyncParams.hits_le
#print axioms JsProof.Test262.AsyncParams.World.global
#print axioms JsProof.Test262.AsyncParams.find
#print axioms JsProof.Test262.AsyncParams.read
#print axioms JsProof.Test262.AsyncParams.prior_binding
#print axioms JsProof.Test262.AsyncParams.uninitialized
#print axioms JsProof.Test262.AsyncParams.no_outer_capture
#print axioms JsProof.Test262.AsyncParams.eval
#print axioms JsProof.Test262.AsyncParams.arguments
#print axioms JsProof.Test262.AsyncParams.runDefault
#print axioms JsProof.Test262.AsyncParams.supplied
#print axioms JsProof.Test262.AsyncParams.missing
#print axioms JsProof.Test262.AsyncParams.missing_iff
#print axioms JsProof.Test262.AsyncParams.choose
#print axioms JsProof.Test262.AsyncParams.computed
#print axioms JsProof.Test262.AsyncParams.evaluated_iff
#print axioms JsProof.Test262.AsyncParams.supplied_exact
#print axioms JsProof.Test262.AsyncParams.undefined_same
#print axioms JsProof.Test262.AsyncParams.default_value
#print axioms JsProof.Test262.AsyncParams.tdz
#print axioms JsProof.Test262.AsyncParams.Attempt
#print axioms JsProof.Test262.AsyncParams.Attempt.increment
#print axioms JsProof.Test262.AsyncParams.attempt
#print axioms JsProof.Test262.AsyncParams.World.after
#print axioms JsProof.Test262.AsyncParams.World.bind
#print axioms JsProof.Test262.AsyncParams.Binding
#print axioms JsProof.Test262.AsyncParams.Binding.prepend
#print axioms JsProof.Test262.AsyncParams.instantiate
#print axioms JsProof.Test262.AsyncParams.Instantiates
#print axioms JsProof.Test262.AsyncParams.instantiates
#print axioms JsProof.Test262.AsyncParams.Attempt.binding
#print axioms JsProof.Test262.AsyncParams.Attempt.raised
#print axioms JsProof.Test262.AsyncParams.pairs
#print axioms JsProof.Test262.AsyncParams.Attempt.pair
#print axioms JsProof.Test262.AsyncParams.Instantiates.paired
#print axioms JsProof.Test262.AsyncParams.Instantiates.written
#print axioms JsProof.Test262.AsyncParams.Instantiates.assigned
#print axioms JsProof.Test262.AsyncParams.Instantiates.faults
#print axioms JsProof.Test262.AsyncParams.Instantiates.stopped
#print axioms JsProof.Test262.AsyncParams.Instantiates.size
#print axioms JsProof.Test262.AsyncParams.Instantiates.precise
#print axioms JsProof.Test262.AsyncParams.prototypeKey
#print axioms JsProof.Test262.AsyncParams.methodKey
#print axioms JsProof.Test262.AsyncParams.lengthKey
#print axioms JsProof.Test262.AsyncParams.functionLength
#print axioms JsProof.Test262.AsyncParams.shape
#print axioms JsProof.Test262.AsyncParams.access
#print axioms JsProof.Test262.AsyncParams.select
#print axioms JsProof.Test262.AsyncParams.length
#print axioms JsProof.Test262.AsyncParams.selected
#print axioms JsProof.Test262.AsyncParams.read_length
#print axioms JsProof.Test262.AsyncParams.all_plain
#print axioms JsProof.Test262.AsyncParams.length_before_default
#print axioms JsProof.Test262.AsyncParams.Comparison
#print axioms JsProof.Test262.AsyncParams.Comparison.ok
#print axioms JsProof.Test262.AsyncParams.Comparison.iff
#print axioms JsProof.Test262.AsyncParams.Body
#print axioms JsProof.Test262.AsyncParams.Body.called
#print axioms JsProof.Test262.AsyncParams.compare
#print axioms JsProof.Test262.AsyncParams.executeBody
#print axioms JsProof.Test262.AsyncParams.executeBody_iff
#print axioms JsProof.Test262.AsyncParams.Stage
#print axioms JsProof.Test262.AsyncParams.Stage.entered
#print axioms JsProof.Test262.AsyncParams.Stage.count
#print axioms JsProof.Test262.AsyncParams.Program.body
#print axioms JsProof.Test262.AsyncParams.Program.stage
#print axioms JsProof.Test262.AsyncParams.entered_iff
#print axioms JsProof.Test262.AsyncParams.count_bound
#print axioms JsProof.Test262.AsyncParams.Program.instantiate
#print axioms JsProof.Test262.AsyncParams.Evaluation
#print axioms JsProof.Test262.AsyncParams.evaluate
#print axioms JsProof.Test262.AsyncParams.evaluation_iff
#print axioms JsProof.Test262.AsyncParams.outer_value
#print axioms JsProof.Test262.AsyncParams.supplied_values
#print axioms JsProof.Test262.AsyncParams.evaluation_exists
#print axioms JsProof.Test262.AsyncParams.Target.actual
#print axioms JsProof.Test262.AsyncParams.compareEffect
#print axioms JsProof.Test262.AsyncParams.countOK
#print axioms JsProof.Test262.AsyncParams.observed
#print axioms JsProof.Test262.AsyncParams.number_iff
#print axioms JsProof.Test262.AsyncParams.count_iff
#print axioms JsProof.Test262.AsyncParams.effect_iff
#print axioms JsProof.Test262.AsyncParams.observed_iff
#print axioms JsProof.Test262.AsyncParams.Native
#print axioms JsProof.Test262.AsyncParams.Fault.value
#print axioms JsProof.Test262.AsyncParams.Native.outcome
#print axioms JsProof.Test262.AsyncParams.Completion
#print axioms JsProof.Test262.AsyncParams.Body.returned
#print axioms JsProof.Test262.AsyncParams.finish
#print axioms JsProof.Test262.AsyncParams.completed
#print axioms JsProof.Test262.AsyncParams.abrupt
#print axioms JsProof.Test262.AsyncParams.thrown_iff
#print axioms JsProof.Test262.AsyncParams.waiting_iff
#print axioms JsProof.Test262.AsyncParams.rejected_without_body
#print axioms JsProof.Test262.AsyncParams.success_body
#print axioms JsProof.Test262.AsyncParams.Listener
#print axioms JsProof.Test262.AsyncParams.listener
#print axioms JsProof.Test262.AsyncParams.Listener.accepts
#print axioms JsProof.Test262.AsyncParams.Listener.describes
#print axioms JsProof.Test262.AsyncParams.Listener.accepts_iff
#print axioms JsProof.Test262.AsyncParams.register
#print axioms JsProof.Test262.AsyncParams.launch
#print axioms JsProof.Test262.AsyncParams.assertionResult
#print axioms JsProof.Test262.AsyncParams.firstReply
#print axioms JsProof.Test262.AsyncParams.secondReply
#print axioms JsProof.Test262.AsyncParams.plan
#print axioms JsProof.Test262.AsyncParams.notification
#print axioms JsProof.Test262.AsyncParams.receipts
#print axioms JsProof.Test262.AsyncParams.deliveries
#print axioms JsProof.Test262.AsyncParams.delivered_iff
#print axioms JsProof.Test262.AsyncParams.double_call
#print axioms JsProof.Test262.AsyncParams.Finished
#print axioms JsProof.Test262.AsyncParams.total
#print axioms JsProof.Test262.AsyncParams.unique
#print axioms JsProof.Test262.AsyncParams.checkQueue
#print axioms JsProof.Test262.AsyncParams.queue_iff
#print axioms JsProof.Test262.AsyncParams.Satisfied
#print axioms JsProof.Test262.AsyncParams.checkEffects
#print axioms JsProof.Test262.AsyncParams.checkEffects_iff
#print axioms JsProof.Test262.AsyncParams.Facts
#print axioms JsProof.Test262.AsyncParams.facts
#print axioms JsProof.Test262.AsyncParams.all_evaluations
#print axioms JsProof.Test262.AsyncParams.source_accepts
#print axioms JsProof.Test262.AsyncParamThrow.Tokens
#print axioms JsProof.Test262.AsyncParamThrow.lexAll
#print axioms JsProof.Test262.AsyncParamThrow.Program
#print axioms JsProof.Test262.AsyncParamThrow.parse
#print axioms JsProof.Test262.AsyncParamThrow.source
#print axioms JsProof.Test262.AsyncParamThrow.Program.check
#print axioms JsProof.Test262.AsyncParamThrow.Post
#print axioms JsProof.Test262.AsyncParamThrow.Program.Passes
#print axioms JsProof.Test262.AsyncParamThrow.Program.check_iff
#print axioms JsProof.Test262.AsyncParamThrow.Pass
#print axioms JsProof.Test262.AsyncParamThrow.pass
#print axioms JsProof.Test262.AsyncParamThrow.Pass.effects
#print axioms JsProof.Test262.AsyncParams.parse
#print axioms JsProof.Test262.AsyncParams.source
#print axioms JsProof.Test262.AsyncParams.native
#print axioms JsProof.Test262.AsyncParams.native_iff
#print axioms JsProof.Test262.AsyncParams.Program.check
#print axioms JsProof.Test262.AsyncParams.Program.Contract
#print axioms JsProof.Test262.AsyncParams.Program.check_contract
#print axioms JsProof.Test262.AsyncParams.Execution
#print axioms JsProof.Test262.AsyncParams.Program.Passes
#print axioms JsProof.Test262.AsyncParams.Program.check_iff
#print axioms JsProof.Test262.AsyncParams.Program.refuted
#print axioms JsProof.Test262.AsyncParams.modes_disjoint
#print axioms JsProof.Test262.AsyncParams.Execution.describes
#print axioms JsProof.Test262.AsyncParams.Execution.fulfilled
#print axioms JsProof.Test262.AsyncParams.Execution.rejected
#print axioms JsProof.Test262.AsyncParams.Post
#print axioms JsProof.Test262.AsyncParams.effects
#print axioms JsProof.Test262.AsyncParams.Pass
#print axioms JsProof.Test262.AsyncParams.pass
#print axioms JsProof.Test262.AsyncParams.Pass.effects
#print axioms JsProof.Test262.AsyncParams.Tests.twice
#print axioms JsProof.Test262.AsyncParams.Tests.prior_binding
#print axioms JsProof.Test262.AsyncParams.Tests.unused_default
#print axioms JsProof.Test262.AsyncParams.Tests.void_and_hole
#print axioms JsProof.Test262.AsyncParams.Tests.async_tdz
#print axioms JsProof.Test262.AsyncParams.Tests.later_tdz
#print axioms JsProof.Test262.AsyncParams.Tests.async_iife
#print axioms JsProof.Test262.AsyncParams.Tests.sync_tdz
#print axioms JsProof.Test262.AsyncParams.Tests.sync_iife
#print axioms JsProof.Test262.AsyncParams.Tests.body_rejected
#print axioms JsProof.Test262.AsyncParams.Tests.body_failed
#print axioms JsProof.Test262.AsyncParams.Tests.tdz_wrong_ctor
#print axioms JsProof.Test262.AsyncParams.Tests.fulfilled_wrong_branch
#print axioms JsProof.Test262.AsyncParams.Tests.count_mismatch
#print axioms JsProof.Test262.AsyncParams.Tests.uncaught_reference
#print axioms JsProof.Test262.AsyncParams.Tests.request_after_throw
#print axioms JsProof.Test262.AsyncParams.Tests.unstarted
#print axioms JsProof.Test262.AsyncParams.Tests.wrong_sync_ctor
#print axioms JsProof.Test262.AsyncParams.Tests.wrong_length
#print axioms JsProof.Test262.AsyncParams.Tests.wrong_effect
#print axioms JsProof.Test262.AsyncParams.Tests.no_next
#print axioms JsProof.Test262.AsyncParams.Tests.invalid_next
#print axioms JsProof.Test262.AsyncParams.Tests.wrong_harness
#print axioms JsProof.Test262.AsyncParams.Tests.shadow_increment
#print axioms JsProof.Test262.AsyncParams.Tests.later_shadow
#print axioms JsProof.Test262.AsyncParams.Tests.unknown
#print axioms JsProof.Test262.AsyncParams.Tests.missing_actual
#print axioms JsProof.Test262.AsyncParams.Tests.duplicate
#print axioms JsProof.Test262.AsyncParams.Tests.forbidden_assert
#print axioms JsProof.Test262.AsyncParams.Tests.forbidden_eval
#print axioms JsProof.Test262.AsyncParams.Tests.forbidden_arguments
#print axioms JsProof.Test262.AsyncParams.Tests.forbidden_call_count
#print axioms JsProof.Test262.AsyncParams.Tests.forbidden_class
#print axioms JsProof.Test262.AsyncParams.Tests.forbidden_outer
#print axioms JsProof.Test262.AsyncParams.Tests.no_asi
#print axioms JsProof.Test262.AsyncParams.Tests.newline_async
#print axioms JsProof.Test262.AsyncParams.Tests.newline_arrow
#print axioms JsProof.Test262.AsyncParams.Tests.newline_throw
#print axioms JsProof.Test262.AsyncParams.Tests.unrepresentable_count
#print axioms JsProof.Test262.AsyncParams.Tests.extra_token
#print axioms JsProof.Test262.AsyncParams.Tests.unknown_spread
#print axioms JsProof.Test262.AsyncParams.Tests.argument_hole
#print axioms JsProof.Test262.AsyncParams.Tests.comma_only
