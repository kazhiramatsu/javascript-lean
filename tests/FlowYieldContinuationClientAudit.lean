import JModelYieldProtocol
import JModelYieldProtocolVisits
import JModelYieldDelivery
import JModelYieldRequest
import JModelYieldRequestVisits
import JModelYieldCommands
import JModelYieldCommandTrace
import JModelYieldCommandVisits
import JModelYieldDelegateFile
import JModelYieldAssignmentSlot
import JModelYieldAssignmentLocate
import JModelYieldAssignmentClose
import JModelYieldAssignmentKey
import JModelYieldAssignmentEnter
import JModelYieldAssignmentResume
import JModelYieldAssignmentRequest
import JModelYieldAssignmentFile

#print axioms JsProof.JSCert.Registered.Delegation.query_iff
#print axioms JsProof.JSCert.Registered.Delegation.sound
#print axioms JsProof.JSCert.Registered.Delegation.complete
#print axioms JsProof.JSCert.Registered.Delegation.budget
#print axioms JsProof.JSCert.Registered.Delegation.bounded
#print axioms JsProof.JSCert.Registered.Delegation.transact_iff
#print axioms JsProof.JSCert.Registered.Delegation.idle
#print axioms JsProof.JSCert.Registered.Delegation.bind
#print axioms JsProof.JSCert.Registered.Delegation.mapped
#print axioms JsProof.JSCert.Registered.Delegation.asked
#print axioms JsProof.JSCert.Registered.Delegation.first
#print axioms JsProof.JSCert.Registered.Delegation.listed
#print axioms JsProof.JSCert.Registered.Delegation.reached_iff
#print axioms JsProof.JSCert.Registered.Delegation.local_iff
#print axioms JsProof.JSCert.Registered.Delegation.local_quiet
#print axioms JsProof.JSCert.Registered.Delegation.cleaned
#print axioms JsProof.JSCert.Registered.Delegation.completed_eq
#print axioms JsProof.JSCert.Registered.Delegation.release_eq
#print axioms JsProof.JSCert.Registered.Delegation.record_iff
#print axioms JsProof.JSCert.Registered.Delegation.delivery_iff
#print axioms JsProof.JSCert.Registered.Delegation.request_iff
#print axioms JsProof.JSCert.Registered.Delegation.record_quiet
#print axioms JsProof.JSCert.Registered.Delegation.delivered
#print axioms JsProof.JSCert.Registered.Delegation.requested
#print axioms JsProof.JSCert.Registered.Delegation.setup
#print axioms JsProof.JSCert.Registered.Delegation.setup_eq
#print axioms JsProof.JSCert.Registered.Delegation.accept_eq
#print axioms JsProof.JSCert.Registered.Delegation.action_iff
#print axioms JsProof.JSCert.Registered.Delegation.cons
#print axioms JsProof.JSCert.Registered.Delegation.run_iff
#print axioms JsProof.JSCert.Registered.Delegation.append
#print axioms JsProof.JSCert.Registered.Delegation.at_instruction
#print axioms JsProof.JSCert.Registered.Delegation.recorded
#print axioms JsProof.JSCert.Registered.Delegation.policy_iff
#print axioms JsProof.JSCert.Registered.Delegation.check_iff
#print axioms JsProof.JSCert.Registered.Delegation.checked_iff
#print axioms JsProof.JSCert.Registered.Delegation.permit
#print axioms JsProof.JSCert.Registered.Delegation.unique
#print axioms JsProof.JSCert.Registered.Delegation.success
#print axioms JsProof.JSCert.Registered.Delegation.decided
#print axioms JsProof.JSCert.Registered.Delegation.file
#print axioms JsProof.JSCert.Registered.YieldAssignment.read_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.pause_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.fallback
#print axioms JsProof.JSCert.Registered.YieldAssignment.descent
#print axioms JsProof.JSCert.Registered.YieldAssignment.elements_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.locate_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.regardless
#print axioms JsProof.JSCert.Registered.YieldAssignment.unwind_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.guarantee_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.closed_iff
#print axioms JsProof.JSCert.Registered.YieldAssignment.priority
#print axioms JsProof.JSCert.Registered.YieldAssignment.after_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.finish_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.continue_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.leave_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.return_iff
#print axioms JsProof.JSCert.Registered.YieldAssignment.setup_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.enter_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.first_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.detached
#print axioms JsProof.JSCert.Registered.YieldAssignment.finishLoop_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.proceed_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.resume_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.restored
#print axioms JsProof.JSCert.Registered.YieldAssignment.restore_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.publish_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.getResult_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.second_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.program_exact
#print axioms JsProof.JSCert.Registered.YieldAssignment.run_iff
#print axioms JsProof.JSCert.Registered.YieldAssignment.unique
#print axioms JsProof.JSCert.Registered.YieldAssignment.checked
#print axioms JsProof.JSCert.Registered.YieldAssignment.file
