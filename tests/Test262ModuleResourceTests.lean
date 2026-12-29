import Test262Reflexivity
import Test262ModuleResource

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 22000
namespace JsProof.Test262.ModuleResource.Control
open Modules (File)

def one (s : String) : List File := [⟨"./case.js",s⟩]
def done := "$DONE();"
def pair (target init key tick value : String) : List File :=
  [⟨"./case.js","import {disposed,resource} from '" ++ target ++
      "';assert(disposed,'done');" ++ done⟩,
    ⟨"./work.js","export let disposed=" ++ init ++ ";await using resource={" ++ key ++
      "(){if(disposed){throw new Error('twice');}" ++ tick ++ "disposed=" ++ value ++
      ";}};export {resource};if(disposed){throw new Error('early');}"⟩]
def methodName := "async [Symbol.asyncDispose]"
def turns := "await 2;await 5;await 12;await 7;"
def ordinary (kind key initial expectation : String) :=
  one ("var disposed=" ++ initial ++ ";var resource={" ++ key ++
    "(){assert.sameValue(disposed," ++ expectation ++ ");disposed=true;" ++ done ++
    "}};" ++ kind ++ " _=resource;assert.sameValue(disposed,false);")
def nested (kind comparison : String) :=
  one (kind ++ " z=null;{" ++ kind ++ " z=undefined;}assert.sameValue(z," ++ comparison ++
    ");if(true){const obj={[Symbol.dispose](){}};" ++ kind ++ " z=obj;assert.sameValue(z,obj);}")

theorem null_sync : Pass false (one "using x=null;") := sound (by kernel_rfl)
theorem null_async : Pass false (one "await using x=null;") := sound (by kernel_rfl)
theorem nested_sync : Pass false (nested "using" "null") := sound (by kernel_rfl)
theorem nested_async : Pass false (nested "await using" "null") := sound (by kernel_rfl)
theorem primitive : Pass false (one "await using x={[Symbol.asyncDispose](){return 8;},};") :=
  sound (by kernel_rfl)
theorem local_sync : Pass true (ordinary "using" "[Symbol.dispose]" "false" "false") :=
  sound (by kernel_rfl)
theorem local_adapted : Pass true (ordinary "await using" "[Symbol.dispose]" "false" "false") :=
  sound (by kernel_rfl)
theorem local_async : Pass true (ordinary "await using" methodName "false" "false") :=
  sound (by kernel_rfl)
theorem suspended : Pass true (pair "./work.js" "false" methodName turns "true") :=
  sound (by kernel_rfl)
theorem wrong_scope : check false (nested "using" "undefined") = false := by kernel_rfl
theorem invalid_symbol : check true (ordinary "using" methodName "false" "false") = false :=
  by kernel_rfl
theorem check_before : check true (ordinary "using" "[Symbol.dispose]" "true" "true") = false :=
  by kernel_rfl
theorem check_inside : check true (ordinary "using" "[Symbol.dispose]" "false" "true") = false :=
  by kernel_rfl
theorem wrong_export : check true (pair "./bad.js" "false" methodName turns "true") = false :=
  by kernel_rfl
theorem extra_file : check true (pair "./work.js" "false" methodName turns "true" ++ one "") = false :=
  by kernel_rfl
theorem not_set : check true (pair "./work.js" "false" methodName turns "false") = false :=
  by kernel_rfl
theorem already_set : check true (pair "./work.js" "true" methodName "" "true") = false :=
  by kernel_rfl
theorem bad_await : check true (pair "./work.js" "false" "[Symbol.dispose]" turns "true") = false :=
  by kernel_rfl
theorem bad_identifier : check false (one "using\nx=null;") = false := by kernel_rfl
theorem bad_keyword : check false (one "await\nusing x=null;") = false := by kernel_rfl
theorem bad_return : check false (one "await using x={[Symbol.asyncDispose](){return\n8;},};") =
    false := by kernel_rfl
theorem missing_channel : check true (one "using x=null;") = false := by kernel_rfl
theorem trailing : check false (one "using x=null;throw x;") = false := by kernel_rfl

end JsProof.Test262.ModuleResource.Control

#print axioms JsProof.Test262.ModuleResource.Mode.selected
#print axioms JsProof.Test262.ModuleResource.hits
#print axioms JsProof.Test262.ModuleResource.absent
#print axioms JsProof.Test262.ModuleResource.registered
#print axioms JsProof.Test262.ModuleResource.wrong_key
#print axioms JsProof.Test262.ModuleResource.dispatched
#print axioms JsProof.Test262.ModuleResource.returns
#print axioms JsProof.Test262.ModuleResource.resumed_once
#print axioms JsProof.Test262.ModuleResource.nullish
#print axioms JsProof.Test262.ModuleResource.nullish_exit
#print axioms JsProof.Test262.ModuleResource.Queue.pausing
#print axioms JsProof.Test262.ModuleResource.Queue.first
#print axioms JsProof.Test262.ModuleResource.Queue.advance
#print axioms JsProof.Test262.ModuleResource.Queue.run
#print axioms JsProof.Test262.ModuleResource.Queue.finish
#print axioms JsProof.Test262.ModuleResource.Queue.released
#print axioms JsProof.Test262.ModuleResource.Queue.immediate
#print axioms JsProof.Test262.ModuleResource.Queue.delivered
#print axioms JsProof.Test262.ModuleResource.Queue.no_early_finish
#print axioms JsProof.Test262.ModuleResource.Queue.Reactions.quiet
#print axioms JsProof.Test262.ModuleResource.exits
#print axioms JsProof.Test262.ModuleResource.linked
#print axioms JsProof.Test262.ModuleResource.separate
#print axioms JsProof.Test262.ModuleResource.installed
#print axioms JsProof.Test262.ModuleResource.marked
#print axioms JsProof.Test262.ModuleResource.Linked.visible
#print axioms JsProof.Test262.ModuleResource.skipped
#print axioms JsProof.Test262.ModuleResource.restores
#print axioms JsProof.Test262.ModuleResource.shadows
#print axioms JsProof.Test262.ModuleResource.Scope.total
#print axioms JsProof.Test262.ModuleResource.verified
#print axioms JsProof.Test262.ModuleResource.Completes.unique
#print axioms JsProof.Test262.ModuleResource.skips
#print axioms JsProof.Test262.ModuleResource.exactly_once
#print axioms JsProof.Test262.ModuleResource.sound
#print axioms JsProof.Test262.ModuleResource.Control.null_sync
#print axioms JsProof.Test262.ModuleResource.Control.null_async
#print axioms JsProof.Test262.ModuleResource.Control.nested_sync
#print axioms JsProof.Test262.ModuleResource.Control.nested_async
#print axioms JsProof.Test262.ModuleResource.Control.primitive
#print axioms JsProof.Test262.ModuleResource.Control.local_sync
#print axioms JsProof.Test262.ModuleResource.Control.local_adapted
#print axioms JsProof.Test262.ModuleResource.Control.local_async
#print axioms JsProof.Test262.ModuleResource.Control.suspended
#print axioms JsProof.Test262.ModuleResource.Control.wrong_scope
#print axioms JsProof.Test262.ModuleResource.Control.invalid_symbol
#print axioms JsProof.Test262.ModuleResource.Control.check_before
#print axioms JsProof.Test262.ModuleResource.Control.check_inside
#print axioms JsProof.Test262.ModuleResource.Control.wrong_export
#print axioms JsProof.Test262.ModuleResource.Control.extra_file
#print axioms JsProof.Test262.ModuleResource.Control.not_set
#print axioms JsProof.Test262.ModuleResource.Control.already_set
#print axioms JsProof.Test262.ModuleResource.Control.bad_await
#print axioms JsProof.Test262.ModuleResource.Control.bad_identifier
#print axioms JsProof.Test262.ModuleResource.Control.bad_keyword
#print axioms JsProof.Test262.ModuleResource.Control.bad_return
#print axioms JsProof.Test262.ModuleResource.Control.missing_channel
#print axioms JsProof.Test262.ModuleResource.Control.trailing
