import Test262AnnexProperty
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AnnexProperty.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def newAlias (expected : String) : String :=
  "(0,eval)(\"var global=fnGlobalObject();assert.sameValue(f," ++ expected ++ ");" ++
    "verifyProperty(global,'f',{enumerable:true,writable:true,configurable:true});" ++
    "if(true)function f(){}else function _f(){}\");"

def invisible (restore : String) : String :=
  "Object.defineProperty(fnGlobalObject(),'f',{value:'x',enumerable:false,writable:true,configurable:true});" ++
    "eval(\"var global=fnGlobalObject();assert.sameValue(f,'x');" ++
    "verifyProperty(global,'f',{enumerable:false,writable:true,configurable:true}" ++ restore ++ ");" ++
    "{function f(){}}\");assert.sameValue(typeof f,'function');" ++
    "verifyProperty(global,'f',{enumerable:false,writable:true,configurable:true});"

theorem recreated : accepted (newAlias "undefined") = true := by kernel_rfl
theorem hidden : accepted (invisible ",{restore:true}") = true := by kernel_rfl
theorem rejected_restore : accepted (invisible "") = false := by kernel_rfl
theorem rejected_initial : accepted (newAlias "'x'") = false := by kernel_rfl
theorem rejected_tail : accepted (newAlias "undefined" ++ "f();") = false := by kernel_rfl
theorem rejected_key :
    accepted "eval(\"var global=fnGlobalObject();assert.sameValue(f,undefined);verifyProperty(global,'global',{enumerable:true,writable:true,configurable:true});{function f(){}}\");" = false := by kernel_rfl
theorem rejected_attributes :
    accepted "eval(\"var global=fnGlobalObject();assert.sameValue(f,undefined);verifyProperty(global,'f',{enumerable:true,writable:true,configurable:false});{function f(){}}\");" = false := by kernel_rfl
theorem no_false_undefined :
    displayed .fresh .block Completions.undefined = Completions.undefined := by kernel_rfl
theorem preserved_true :
    displayed .fresh .block Completions.empty = Completions.returned (.bool true) := by kernel_rfl

end JsProof.Test262.AnnexProperty.Tests

#print axioms JsProof.Test262.AnnexProperty.self
#print axioms JsProof.Test262.AnnexProperty.alias
#print axioms JsProof.Test262.AnnexProperty.bound
#print axioms JsProof.Test262.AnnexProperty.view
#print axioms JsProof.Test262.AnnexProperty.allowed
#print axioms JsProof.Test262.AnnexProperty.permit
#print axioms JsProof.Test262.AnnexProperty.project
#print axioms JsProof.Test262.AnnexProperty.Projection
#print axioms JsProof.Test262.AnnexProperty.project_iff
#print axioms JsProof.Test262.AnnexProperty.expectation
#print axioms JsProof.Test262.AnnexProperty.afterProbe
#print axioms JsProof.Test262.AnnexProperty.probe
#print axioms JsProof.Test262.AnnexProperty.Probe
#print axioms JsProof.Test262.AnnexProperty.probe_iff
#print axioms JsProof.Test262.AnnexProperty.Probe.after
#print axioms JsProof.Test262.AnnexProperty.Initial
#print axioms JsProof.Test262.AnnexProperty.Initial.flags
#print axioms JsProof.Test262.AnnexProperty.Initial.prior
#print axioms JsProof.Test262.AnnexProperty.Initial.value
#print axioms JsProof.Test262.AnnexProperty.start
#print axioms JsProof.Test262.AnnexProperty.first
#print axioms JsProof.Test262.AnnexProperty.started
#print axioms JsProof.Test262.AnnexProperty.prepare
#print axioms JsProof.Test262.AnnexProperty.additional
#print axioms JsProof.Test262.AnnexProperty.Prepared
#print axioms JsProof.Test262.AnnexProperty.prelude
#print axioms JsProof.Test262.AnnexProperty.prepared
#print axioms JsProof.Test262.AnnexProperty.prepare_iff
#print axioms JsProof.Test262.AnnexProperty.publish
#print axioms JsProof.Test262.AnnexProperty.Published
#print axioms JsProof.Test262.AnnexProperty.publish_iff
#print axioms JsProof.Test262.AnnexProperty.Published.lookup
#print axioms JsProof.Test262.AnnexProperty.Published.visible
#print axioms JsProof.Test262.AnnexProperty.identity
#print axioms JsProof.Test262.AnnexProperty.Published.name
#print axioms JsProof.Test262.AnnexProperty.prior
#print axioms JsProof.Test262.AnnexProperty.verify
#print axioms JsProof.Test262.AnnexProperty.Request
#print axioms JsProof.Test262.AnnexProperty.source
#print axioms JsProof.Test262.AnnexProperty.Body
#print axioms JsProof.Test262.AnnexProperty.inside
#print axioms JsProof.Test262.AnnexProperty.Program
#print axioms JsProof.Test262.AnnexProperty.parse
#print axioms JsProof.Test262.AnnexProperty.Linked
#print axioms JsProof.Test262.AnnexProperty.linked
#print axioms JsProof.Test262.AnnexProperty.observe
#print axioms JsProof.Test262.AnnexProperty.observe_iff
#print axioms JsProof.Test262.AnnexProperty.finish
#print axioms JsProof.Test262.AnnexProperty.Finished
#print axioms JsProof.Test262.AnnexProperty.finish_iff
#print axioms JsProof.Test262.AnnexProperty.execute
#print axioms JsProof.Test262.AnnexProperty.Steps
#print axioms JsProof.Test262.AnnexProperty.execute_iff
#print axioms JsProof.Test262.AnnexProperty.check
#print axioms JsProof.Test262.AnnexProperty.Observed
#print axioms JsProof.Test262.AnnexProperty.check_iff
#print axioms JsProof.Test262.AnnexProperty.fn
#print axioms JsProof.Test262.AnnexProperty.middle
#print axioms JsProof.Test262.AnnexProperty.finalSlot
#print axioms JsProof.Test262.AnnexProperty.middle_eq
#print axioms JsProof.Test262.AnnexProperty.Finished.result
#print axioms JsProof.Test262.AnnexProperty.Snapshots
#print axioms JsProof.Test262.AnnexProperty.Steps.result
#print axioms JsProof.Test262.AnnexProperty.fresh_recreated
#print axioms JsProof.Test262.AnnexProperty.hidden_removed
#print axioms JsProof.Test262.AnnexProperty.fixed_persists
#print axioms JsProof.Test262.AnnexProperty.deterministic
#print axioms JsProof.Test262.AnnexProperty.enclose
#print axioms JsProof.Test262.AnnexProperty.displayed
#print axioms JsProof.Test262.AnnexProperty.prior_display
#print axioms JsProof.Test262.AnnexProperty.fresh_display
#print axioms JsProof.Test262.AnnexProperty.fresh_nonempty
#print axioms JsProof.Test262.AnnexProperty.lex
#print axioms JsProof.Test262.AnnexProperty.Pass
#print axioms JsProof.Test262.AnnexProperty.pass_sloppy
#print axioms JsProof.Test262.AnnexProperty.replay
#print axioms JsProof.Test262.AnnexProperty.no_strict
#print axioms JsProof.Test262.AnnexProperty.Pass.argument
#print axioms JsProof.Test262.AnnexProperty.Tests.recreated
#print axioms JsProof.Test262.AnnexProperty.Tests.hidden
#print axioms JsProof.Test262.AnnexProperty.Tests.rejected_restore
#print axioms JsProof.Test262.AnnexProperty.Tests.rejected_initial
#print axioms JsProof.Test262.AnnexProperty.Tests.rejected_tail
#print axioms JsProof.Test262.AnnexProperty.Tests.rejected_key
#print axioms JsProof.Test262.AnnexProperty.Tests.rejected_attributes
#print axioms JsProof.Test262.AnnexProperty.Tests.no_false_undefined
#print axioms JsProof.Test262.AnnexProperty.Tests.preserved_true
