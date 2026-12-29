import Test262DynamicDeferred
import Test262DynamicDeferredAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000
namespace JsProof.Test262.DynamicDeferred.Control

private def load (s : String) (body := "/* empty */") : List Modules.File :=
  [⟨"./a.js",s⟩,⟨"./empty.js",body⟩]

theorem direct : ∀ strict, Pass strict (load "import.defer('./empty.js');") :=
  both (by kernel_rfl)
theorem dormantBody : ∀ strict, Pass strict
    (load "var smoosh;function smoosh(){} if(true){import.defer('./empty.js');}") :=
  both (by kernel_rfl)
theorem withObject : Pass false (load
    "with(import.defer('./empty.js')){assert.sameValue(then,Promise.prototype.then);assert.sameValue(constructor,Promise);}") :=
  sound (by kernel_rfl)
theorem strictWith : check true (load "with({}){import.defer('./empty.js');}") = false := by kernel_rfl
theorem wrongSubject : check false (load "import.defer('./absent.js');") = false := by kernel_rfl
theorem noLink : check true [⟨"./a.js","import.defer('./empty.js');"⟩] = false := by kernel_rfl
theorem wrongPhase : check true (load "import.source('./empty.js');") = false := by kernel_rfl
theorem ordinary : check true (load "import('./empty.js');") = false := by kernel_rfl
theorem activeLeaf : check true (load "import.defer('./empty.js');" "throw 'bad';") = false := by kernel_rfl
theorem badEffect : check true (load "import.defer('./empty.js');sideEffect();") = false := by kernel_rfl
theorem extra : check false (load "import.defer('./empty.js',opts);") = false := by kernel_rfl

private def throwing (phase : String) (result := "stopped") : List Modules.File :=
  [⟨"./a.js","const tag={toString(){throw 'stopped';}};import." ++ phase ++
    "(tag).catch(err=>{assert.sameValue(err,'" ++ result ++ "');}).then($DONE,$DONE);"⟩]

theorem rejects : ∀ strict, DynamicDeferredAbrupt.Pass strict (throwing "defer") :=
  DynamicDeferredAbrupt.both (by kernel_rfl)

theorem wrongError : DynamicDeferredAbrupt.check false (throwing "defer" "changed") = false :=
  by kernel_rfl
theorem wrongConversion : DynamicDeferredAbrupt.check false (throwing "source") = false :=
  by kernel_rfl
theorem extraLoad : DynamicDeferredAbrupt.check false (throwing "defer" ++ [⟨"./other.js",""⟩]) =
    false := by kernel_rfl

end JsProof.Test262.DynamicDeferred.Control

#print axioms JsProof.Test262.DynamicDeferred.available
#print axioms JsProof.Test262.DynamicDeferred.delivers
#print axioms JsProof.Test262.DynamicDeferred.accepted
#print axioms JsProof.Test262.DynamicDeferred.sound
#print axioms JsProof.Test262.DynamicDeferred.both
#print axioms JsProof.Test262.DynamicDeferred.Control.direct
#print axioms JsProof.Test262.DynamicDeferred.Control.dormantBody
#print axioms JsProof.Test262.DynamicDeferred.Control.withObject
#print axioms JsProof.Test262.DynamicDeferred.Control.strictWith
#print axioms JsProof.Test262.DynamicDeferred.Control.wrongSubject
#print axioms JsProof.Test262.DynamicDeferred.Control.noLink
#print axioms JsProof.Test262.DynamicDeferred.Control.wrongPhase
#print axioms JsProof.Test262.DynamicDeferred.Control.ordinary
#print axioms JsProof.Test262.DynamicDeferred.Control.activeLeaf
#print axioms JsProof.Test262.DynamicDeferred.Control.badEffect
#print axioms JsProof.Test262.DynamicDeferred.Control.extra
#print axioms JsProof.Test262.DynamicDeferred.Control.rejects
#print axioms JsProof.Test262.DynamicDeferred.Control.wrongError
#print axioms JsProof.Test262.DynamicDeferred.Control.wrongConversion
#print axioms JsProof.Test262.DynamicDeferred.Control.extraLoad
#print axioms JsProof.Test262.DynamicDeferredAbrupt.decoded
#print axioms JsProof.Test262.DynamicDeferredAbrupt.sound
#print axioms JsProof.Test262.DynamicDeferredAbrupt.both
#print axioms JsProof.Test262.DynamicDeferredAbrupt.Rejected.no_load
#print axioms JsProof.Test262.DynamicDeferredAbrupt.Rejected.finished
#print axioms JsProof.Test262.DynamicLiteral.decoded
#print axioms JsProof.Test262.DynamicLiteral.step
