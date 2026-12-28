import Test262WithTyped
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.WithTyped.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def setup (key config : String) :=
  "var typedArray=new Int32Array(2);var env=Object.create(typedArray);" ++
  "Object.defineProperty(env,'" ++ key ++ "',{configurable:" ++ config ++ ",value:9,});with(env){"

def finalCheck :=
  "}assert.sameValue(Object.getOwnPropertyDescriptor(env,'NaN'),undefined);"

def update := "NaN=(delete env.NaN,3);"

def callbackBody (directive error : String) :=
  setup "NaN" "true" ++ "assert.throws(" ++ error ++
  ",function(){'" ++ directive ++ "';" ++ update ++ "});" ++ finalCheck

theorem strict_callback : accepted (callbackBody "use strict" "ReferenceError") = true :=
  by kernel_rfl

theorem ordinary : accepted (setup "NaN" "true" ++ update ++ finalCheck) = true :=
  by kernel_rfl

theorem negative_zero :
    valid (array 7).record .negZero = false := negative_zero_invalid _

theorem positive_zero : valid (array 7).record .posZero = true := by kernel_rfl

theorem empty_extent : valid (array 0).record .posZero = false := by kernel_rfl

theorem detached :
    valid { (array 7).record with capacity := .detached } .posZero = false := by kernel_rfl

theorem wrong_error : accepted (callbackBody "use strict" "TypeError") = false :=
  by kernel_rfl

theorem escaped_directive :
    accepted (callbackBody "use\\x20strict" "ReferenceError") = false :=
  by kernel_rfl

theorem wrong_property : accepted (setup "0" "true" ++ update ++ finalCheck) = false :=
  by kernel_rfl

theorem nonconfigurable : accepted (setup "NaN" "false" ++ update ++ finalCheck) = false :=
  by kernel_rfl

theorem same_receiver_unsupported :
    delegate (array 1).record [78,97,78] 2 Objects.Value.undef
      (realm object Objects.DataViews.zeros) = none := by kernel_rfl

theorem no_query : accepted (setup "NaN" "true" ++ update ++ "}") = false :=
  by kernel_rfl

theorem no_followup :
    accepted (setup "NaN" "true" ++ update ++ finalCheck ++ "env.NaN=4;") = false :=
  by kernel_rfl

end JsProof.Test262.WithTyped.Tests

#print axioms JsProof.Test262.WithTyped.canonical
#print axioms JsProof.Test262.WithTyped.canonical_iff
#print axioms JsProof.Test262.WithTyped.valid
#print axioms JsProof.Test262.WithTyped.InBounds
#print axioms JsProof.Test262.WithTyped.valid_iff
#print axioms JsProof.Test262.WithTyped.nan_invalid
#print axioms JsProof.Test262.WithTyped.negative_zero_invalid
#print axioms JsProof.Test262.WithTyped.nan_key
#print axioms JsProof.Test262.WithTyped.negative_zero_key
#print axioms JsProof.Test262.WithTyped.still
#print axioms JsProof.Test262.WithTyped.delegate
#print axioms JsProof.Test262.WithTyped.write
#print axioms JsProof.Test262.WithTyped.Absent
#print axioms JsProof.Test262.WithTyped.still_iff
#print axioms JsProof.Test262.WithTyped.true_unchanged
#print axioms JsProof.Test262.WithTyped.strict_gone
#print axioms JsProof.Test262.WithTyped.sloppy_gone
#print axioms JsProof.Test262.WithTyped.array
#print axioms JsProof.Test262.WithTyped.global
#print axioms JsProof.Test262.WithTyped.object
#print axioms JsProof.Test262.WithTyped.fields
#print axioms JsProof.Test262.WithTyped.configured
#print axioms JsProof.Test262.WithTyped.configured_own
#print axioms JsProof.Test262.WithTyped.Storage
#print axioms JsProof.Test262.WithTyped.realm
#print axioms JsProof.Test262.WithTyped.start
#print axioms JsProof.Test262.WithTyped.started
#print axioms JsProof.Test262.WithTyped.chain
#print axioms JsProof.Test262.WithTyped.context
#print axioms JsProof.Test262.WithTyped.retained
#print axioms JsProof.Test262.WithTyped.erase
#print axioms JsProof.Test262.WithTyped.deleted
#print axioms JsProof.Test262.WithTyped.removed
#print axioms JsProof.Test262.WithTyped.referenceError
#print axioms JsProof.Test262.WithTyped.assign
#print axioms JsProof.Test262.WithTyped.interrupted
#print axioms JsProof.Test262.WithTyped.delegated
#print axioms JsProof.Test262.WithTyped.Program
#print axioms JsProof.Test262.WithTyped.Observation
#print axioms JsProof.Test262.WithTyped.bindings
#print axioms JsProof.Test262.WithTyped.outer
#print axioms JsProof.Test262.WithTyped.expect
#print axioms JsProof.Test262.WithTyped.consume
#print axioms JsProof.Test262.WithTyped.run
#print axioms JsProof.Test262.WithTyped.completed
#print axioms JsProof.Test262.WithTyped.check
#print axioms JsProof.Test262.WithTyped.Observed
#print axioms JsProof.Test262.WithTyped.check_iff
#print axioms JsProof.Test262.WithTyped.unchanged
#print axioms JsProof.Test262.WithTyped.clean
#print axioms JsProof.Test262.WithTyped.unescaped
#print axioms JsProof.Test262.WithTyped.prepare
#print axioms JsProof.Test262.WithTyped.callback
#print axioms JsProof.Test262.WithTyped.observation
#print axioms JsProof.Test262.WithTyped.complete
#print axioms JsProof.Test262.WithTyped.parse
#print axioms JsProof.Test262.WithTyped.parsed
#print axioms JsProof.Test262.WithTyped.lex
#print axioms JsProof.Test262.WithTyped.Pass
#print axioms JsProof.Test262.WithTyped.pass_sloppy
#print axioms JsProof.Test262.WithTyped.replay
#print axioms JsProof.Test262.WithTyped.no_strict
#print axioms JsProof.Test262.WithTyped.Tests.strict_callback
#print axioms JsProof.Test262.WithTyped.Tests.ordinary
#print axioms JsProof.Test262.WithTyped.Tests.negative_zero
#print axioms JsProof.Test262.WithTyped.Tests.positive_zero
#print axioms JsProof.Test262.WithTyped.Tests.empty_extent
#print axioms JsProof.Test262.WithTyped.Tests.detached
#print axioms JsProof.Test262.WithTyped.Tests.wrong_error
#print axioms JsProof.Test262.WithTyped.Tests.escaped_directive
#print axioms JsProof.Test262.WithTyped.Tests.wrong_property
#print axioms JsProof.Test262.WithTyped.Tests.nonconfigurable
#print axioms JsProof.Test262.WithTyped.Tests.same_receiver_unsupported
#print axioms JsProof.Test262.WithTyped.Tests.no_query
#print axioms JsProof.Test262.WithTyped.Tests.no_followup
