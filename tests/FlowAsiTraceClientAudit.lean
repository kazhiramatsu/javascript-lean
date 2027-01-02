import JModelRequestLayer
import JModelAsiMachine
import JModelAsiForward
import JModelAsiBudget
import JModelAsiStatement
import JModelAsiComplete
import JModelAsiCompose
import JModelAsiFile
import JModelAsiExample
import JModelRequestEval
import JModelRequestChain
import JModelAsiDispatch
import JModelAsiDepth
import JModelAsiDeclarations
import JModelAsiLines
import JModelAsiHoist
import JModelAsiSplit
import JModelAsiCallFile

#print axioms JsProof.JSCert.Registered.RequestLayer.action
#print axioms JsProof.JSCert.Registered.RequestLayer.send
#print axioms JsProof.JSCert.Registered.RequestLayer.bind
#print axioms JsProof.JSCert.Registered.RequestLayer.induction_rule
#print axioms JsProof.JSCert.Registered.AsiMachine.trace_iff
#print axioms JsProof.JSCert.Registered.AsiMachine.atom
#print axioms JsProof.JSCert.Registered.AsiMachine.request
#print axioms JsProof.JSCert.Registered.AsiMachine.turn_eq
#print axioms JsProof.JSCert.Registered.AsiMachine.turn_runs
#print axioms JsProof.JSCert.Registered.AsiMachine.loops_run
#print axioms JsProof.JSCert.Registered.AsiMachine.runs
#print axioms JsProof.JSCert.Registered.AsiMachine.seen
#print axioms JsProof.JSCert.Registered.AsiMachine.requested
#print axioms JsProof.JSCert.Registered.AsiMachine.sequence_ok
#print axioms JsProof.JSCert.Registered.AsiMachine.choose_ok
#print axioms JsProof.JSCert.Registered.AsiMachine.eventually
#print axioms JsProof.JSCert.Registered.AsiMachine.stable_turn
#print axioms JsProof.JSCert.Registered.AsiMachine.done
#print axioms JsProof.JSCert.Registered.AsiMachine.more
#print axioms JsProof.JSCert.Registered.AsiMachine.closed
#print axioms JsProof.JSCert.Registered.AsiMachine.stable
#print axioms JsProof.JSCert.Registered.AsiMachine.complete
#print axioms JsProof.JSCert.Registered.AsiMachine.evaluated
#print axioms JsProof.JSCert.Registered.AsiMachine.unique
#print axioms JsProof.JSCert.Registered.AsiMachine.resume_after
#print axioms JsProof.JSCert.Registered.AsiMachine.normal_next
#print axioms JsProof.JSCert.Registered.AsiMachine.abrupt_next
#print axioms JsProof.JSCert.Registered.AsiMachine.empty_next
#print axioms JsProof.JSCert.Registered.AsiMachine.explicit_next
#print axioms JsProof.JSCert.Registered.AsiMachine.observed
#print axioms JsProof.JSCert.Registered.AsiMachine.file
#print axioms JsProof.JSCert.Registered.AsiMachine.checked
#print axioms JsProof.JSCert.Registered.AsiMachine.Example.incomplete
#print axioms JsProof.JSCert.Registered.AsiMachine.Example.reached
#print axioms JsProof.JSCert.Registered.AsiMachine.Example.unbounded
#print axioms JsProof.JSCert.Registered.RequestLayer.receive
#print axioms JsProof.JSCert.Registered.RequestLayer.sequence
#print axioms JsProof.JSCert.Registered.RequestLayer.atomic
#print axioms JsProof.JSCert.Registered.RequestLayer.realize
#print axioms JsProof.JSCert.Registered.RequestLayer.Implements.bound
#print axioms JsProof.JSCert.Registered.RequestLayer.Implements.closed
#print axioms JsProof.JSCert.Registered.RequestLayer.Implements.expand
#print axioms JsProof.JSCert.Registered.RequestLayer.Implements.iff
#print axioms JsProof.JSCert.Registered.RequestLayer.Implements.trace
#print axioms JsProof.JSCert.Registered.AsiCall.asked
#print axioms JsProof.JSCert.Registered.AsiCall.delivered
#print axioms JsProof.JSCert.Registered.AsiCall.invoked
#print axioms JsProof.JSCert.Registered.AsiCall.argument_effect
#print axioms JsProof.JSCert.Registered.AsiCall.instruction_eq
#print axioms JsProof.JSCert.Registered.AsiCall.implementation
#print axioms JsProof.JSCert.Registered.AsiCall.evaluated
#print axioms JsProof.JSCert.Registered.AsiCall.trace
#print axioms JsProof.JSCert.Registered.AsiCall.guarded
#print axioms JsProof.JSCert.Registered.AsiCall.written
#print axioms JsProof.JSCert.Registered.AsiCall.initialized
#print axioms JsProof.JSCert.Registered.AsiCall.executes
#print axioms JsProof.JSCert.Registered.AsiCall.trace_iff
#print axioms JsProof.JSCert.Registered.AsiCall.installed
#print axioms JsProof.JSCert.Registered.AsiCall.prepared
#print axioms JsProof.JSCert.Registered.AsiCall.append
#print axioms JsProof.JSCert.Registered.AsiCall.starts
#print axioms JsProof.JSCert.Registered.AsiCall.compose
#print axioms JsProof.JSCert.Registered.AsiCall.observed
#print axioms JsProof.JSCert.Registered.AsiCall.file
#print axioms JsProof.JSCert.Registered.AsiCall.checked
