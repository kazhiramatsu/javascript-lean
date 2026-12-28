import Test262CallParameter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.CallParameter.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false



def generator (suffix : String) :=
  "var x='a';var probe1, probe2;(function*(_=probe1=function(){return x;}," ++
  "...[__=(eval('var x=\"bb\";'),probe2=function(){return x;})]){}()" ++ suffix ++
  ");assert.sameValue(probe1(),'bb');assert.sameValue(probe2(),'bb');"

theorem both : accepted (generator ".next()") = true := by kernel_rfl
theorem no_next : accepted (generator "") = false := by kernel_rfl

def arrow (line rest want : String) :=
  "var x='a';var probeParam,probeBody;((" ++ rest ++
  "[_=(eval('var x=\"bb\";'),probeParam=function(){return x;})])" ++
  line ++ "=>{probeBody=function(){return x;}})();assert.sameValue(probeParam(),'bb');" ++
  "assert.sameValue(probeBody(),'" ++ want ++ "');"

theorem both_visible : accepted (arrow "" "..." "bb") = true := by kernel_rfl
theorem no_line : accepted (arrow "/*\n*/" "..." "bb") = false := by kernel_rfl
theorem rest_spelling : accepted (arrow "" ". . ." "bb") = false := by kernel_rfl
theorem wrong_body : accepted (arrow "" "..." "a") = false := by kernel_rfl

def yieldId (star : String) :=
  "var yield=12;var paramValue;function*g(){function" ++ star ++ " f(x=yield){" ++
  "paramValue=x;}f();}g().next();assert.sameValue(paramValue,12);"

theorem ordinary : accepted (yieldId "") = true := by kernel_rfl
theorem no_generator_default : accepted (yieldId "*") = false := by kernel_rfl
theorem no_strict_body : ¬Pass true (yieldId "") := no_strict _

end JsProof.Test262.CallParameter.Tests

#print axioms JsProof.Test262.CallParameter.Activation
#print axioms JsProof.Test262.CallParameter.seek
#print axioms JsProof.Test262.CallParameter.Activation.lookup
#print axioms JsProof.Test262.CallParameter.Activation.project
#print axioms JsProof.Test262.CallParameter.route
#print axioms JsProof.Test262.CallParameter.combined
#print axioms JsProof.Test262.CallParameter.layer
#print axioms JsProof.Test262.CallParameter.read_cons
#print axioms JsProof.Test262.CallParameter.read_global
#print axioms JsProof.Test262.CallParameter.preserves
#print axioms JsProof.Test262.CallParameter.reads_iff
#print axioms JsProof.Test262.CallParameter.callee_visible
#print axioms JsProof.Test262.CallParameter.Form
#print axioms JsProof.Test262.CallParameter.Form.target
#print axioms JsProof.Test262.CallParameter.Form.arrowFn
#print axioms JsProof.Test262.CallParameter.Form.resume
#print axioms JsProof.Test262.CallParameter.Form.args
#print axioms JsProof.Test262.CallParameter.direct
#print axioms JsProof.Test262.CallParameter.dispatched_empty
#print axioms JsProof.Test262.CallParameter.Rest.prior
#print axioms JsProof.Test262.CallParameter.Rest.element
#print axioms JsProof.Test262.CallParameter.Rest.first
#print axioms JsProof.Test262.CallParameter.Rest.remainder
#print axioms JsProof.Test262.CallParameter.Rest.finalState
#print axioms JsProof.Test262.CallParameter.Rest.first_done
#print axioms JsProof.Test262.CallParameter.Rest.rest_empty
#print axioms JsProof.Test262.CallParameter.Rest.collect
#print axioms JsProof.Test262.CallParameter.Rest.collect_ok
#print axioms JsProof.Test262.CallParameter.Rest.done_once
#print axioms JsProof.Test262.CallParameter.firstName
#print axioms JsProof.Test262.CallParameter.lastName
#print axioms JsProof.Test262.CallParameter.slot
#print axioms JsProof.Test262.CallParameter.names
#print axioms JsProof.Test262.CallParameter.interval
#print axioms JsProof.Test262.CallParameter.evaluate
#print axioms JsProof.Test262.CallParameter.eval_scope
#print axioms JsProof.Test262.CallParameter.no_clash
#print axioms JsProof.Test262.CallParameter.seed
#print axioms JsProof.Test262.CallParameter.initializer
#print axioms JsProof.Test262.CallParameter.saveAt
#print axioms JsProof.Test262.CallParameter.initializeSlot
#print axioms JsProof.Test262.CallParameter.before
#print axioms JsProof.Test262.CallParameter.bindEval
#print axioms JsProof.Test262.CallParameter.installRest
#print axioms JsProof.Test262.CallParameter.captureBody
#print axioms JsProof.Test262.CallParameter.invoke
#print axioms JsProof.Test262.CallParameter.save_keeps
#print axioms JsProof.Test262.CallParameter.before_eval
#print axioms JsProof.Test262.CallParameter.added
#print axioms JsProof.Test262.CallParameter.pending
#print axioms JsProof.Test262.CallParameter.Output
#print axioms JsProof.Test262.CallParameter.returnToScript
#print axioms JsProof.Test262.CallParameter.attempt
#print axioms JsProof.Test262.CallParameter.phase
#print axioms JsProof.Test262.CallParameter.ready
#print axioms JsProof.Test262.CallParameter.no_turn
#print axioms JsProof.Test262.CallParameter.attempt_iff
#print axioms JsProof.Test262.CallParameter.drive
#print axioms JsProof.Test262.CallParameter.Trace
#print axioms JsProof.Test262.CallParameter.drive_iff
#print axioms JsProof.Test262.CallParameter.effects
#print axioms JsProof.Test262.CallParameter.Identifier.valid
#print axioms JsProof.Test262.CallParameter.Identifier.ordinary_only
#print axioms JsProof.Test262.CallParameter.Identifier.root
#print axioms JsProof.Test262.CallParameter.Identifier.defaultValue
#print axioms JsProof.Test262.CallParameter.Identifier.nested
#print axioms JsProof.Test262.CallParameter.Identifier.next
#print axioms JsProof.Test262.CallParameter.Identifier.unpublished
#print axioms JsProof.Test262.CallParameter.Identifier.forbidden
#print axioms JsProof.Test262.CallParameter.Identifier.reads
#print axioms JsProof.Test262.CallParameter.Identifier.next_iff
#print axioms JsProof.Test262.CallParameter.Program
#print axioms JsProof.Test262.CallParameter.Observed
#print axioms JsProof.Test262.CallParameter.check
#print axioms JsProof.Test262.CallParameter.check_iff
#print axioms JsProof.Test262.CallParameter.paired
#print axioms JsProof.Test262.CallParameter.lex
#print axioms JsProof.Test262.CallParameter.Read.openCall
#print axioms JsProof.Test262.CallParameter.Read.openBody
#print axioms JsProof.Test262.CallParameter.Read.close
#print axioms JsProof.Test262.CallParameter.Read.capture
#print axioms JsProof.Test262.CallParameter.Read.checkStart
#print axioms JsProof.Test262.CallParameter.Read.probe
#print axioms JsProof.Test262.CallParameter.Read.rest
#print axioms JsProof.Test262.CallParameter.Read.identifier
#print axioms JsProof.Test262.CallParameter.grammar
#print axioms JsProof.Test262.CallParameter.parse
#print axioms JsProof.Test262.CallParameter.parse_iff
#print axioms JsProof.Test262.CallParameter.Pass
#print axioms JsProof.Test262.CallParameter.pass_sloppy
#print axioms JsProof.Test262.CallParameter.replay
#print axioms JsProof.Test262.CallParameter.Pass.result
#print axioms JsProof.Test262.CallParameter.no_strict
#print axioms JsProof.Test262.CallParameter.Tests.both
#print axioms JsProof.Test262.CallParameter.Tests.no_next
#print axioms JsProof.Test262.CallParameter.Tests.both_visible
#print axioms JsProof.Test262.CallParameter.Tests.no_line
#print axioms JsProof.Test262.CallParameter.Tests.rest_spelling
#print axioms JsProof.Test262.CallParameter.Tests.wrong_body
#print axioms JsProof.Test262.CallParameter.Tests.ordinary
#print axioms JsProof.Test262.CallParameter.Tests.no_generator_default
#print axioms JsProof.Test262.CallParameter.Tests.no_strict_body
