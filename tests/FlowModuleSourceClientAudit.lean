import JModelModuleSourceQueue
import JModelModuleSourceInspect
import JModelModuleSourceWake
import JModelModuleSourceAwait
import JModelModuleSourceTransfer
import JModelModuleSourceThrows
import JModelModuleSourcePaths
import JModelModuleSourceIndirect
import JModelModuleSourceGuard
import JModelModuleSourceLoad
import JModelModuleSourceTrap
import JModelModuleSourceDenials
import JModelModuleSourceRefusal

#print axioms JsProof.JSCert.Registered.SourceQueue.update_eq
#print axioms JsProof.JSCert.Registered.SourceQueue.update_iff
#print axioms JsProof.JSCert.Registered.SourceQueue.advance_step
#print axioms JsProof.JSCert.Registered.SourceQueue.advance_zero
#print axioms JsProof.JSCert.Registered.SourceQueue.cut
#print axioms JsProof.JSCert.Registered.SourceQueue.unique
#print axioms JsProof.JSCert.Registered.SourceInspect.eqBit
#print axioms JsProof.JSCert.Registered.SourceInspect.guard_ok
#print axioms JsProof.JSCert.Registered.SourceInspect.read_iff
#print axioms JsProof.JSCert.Registered.SourceInspect.type_iff
#print axioms JsProof.JSCert.Registered.SourceInspect.inheritance
#print axioms JsProof.JSCert.Registered.SourceWake.schedule_eq
#print axioms JsProof.JSCert.Registered.SourceWake.schedule_iff
#print axioms JsProof.JSCert.Registered.SourceWake.inspect_iff
#print axioms JsProof.JSCert.Registered.SourceWake.done_iff
#print axioms JsProof.JSCert.Registered.SourceAwait.steps_iff
#print axioms JsProof.JSCert.Registered.SourceAwait.timing
#print axioms JsProof.JSCert.Registered.SourceAwait.script_iff
#print axioms JsProof.JSCert.Registered.SourceAwait.supplied
#print axioms JsProof.JSCert.Registered.SourceAwait.received_iff
#print axioms JsProof.JSCert.Registered.SourceAwait.file
#print axioms JsProof.JSCert.Registered.SourceTransfer.forward_eq
#print axioms JsProof.JSCert.Registered.SourceTransfer.reaction_eq
#print axioms JsProof.JSCert.Registered.SourceTransfer.next_iff
#print axioms JsProof.JSCert.Registered.SourceTransfer.opening_iff
#print axioms JsProof.JSCert.Registered.SourceThrows.drains
#print axioms JsProof.JSCert.Registered.SourceThrows.terminal_iff
#print axioms JsProof.JSCert.Registered.SourceThrows.length
#print axioms JsProof.JSCert.Registered.SourceThrows.session_iff
#print axioms JsProof.JSCert.Registered.SourceThrows.both
#print axioms JsProof.JSCert.Registered.SourcePaths.leaf_iff
#print axioms JsProof.JSCert.Registered.SourcePaths.script_iff
#print axioms JsProof.JSCert.Registered.SourcePaths.through_iff
#print axioms JsProof.JSCert.Registered.SourcePaths.absent
#print axioms JsProof.JSCert.Registered.SourceIndirect.evidence_iff
#print axioms JsProof.JSCert.Registered.SourceIndirect.distinct
#print axioms JsProof.JSCert.Registered.SourceIndirect.file
#print axioms JsProof.JSCert.Registered.SourceGuard.covered
#print axioms JsProof.JSCert.Registered.SourceGuard.scan_iff
#print axioms JsProof.JSCert.Registered.SourceGuard.script_iff
#print axioms JsProof.JSCert.Registered.SourceGuard.files_iff
#print axioms JsProof.JSCert.Registered.SourceLoad.request_iff
#print axioms JsProof.JSCert.Registered.SourceLoad.load_iff
#print axioms JsProof.JSCert.Registered.SourceLoad.keys_eq
#print axioms JsProof.JSCert.Registered.SourceLoad.blocked
#print axioms JsProof.JSCert.Registered.SourceLoad.refusal_iff
#print axioms JsProof.JSCert.Registered.SourceLoad.reaches_link
#print axioms JsProof.JSCert.Registered.SourceTrap.missing
#print axioms JsProof.JSCert.Registered.SourceTrap.feasible
#print axioms JsProof.JSCert.Registered.SourceTrap.always
#print axioms JsProof.JSCert.Registered.SourceTrap.ordinary
#print axioms JsProof.JSCert.Registered.SourceDenials.opening_iff
#print axioms JsProof.JSCert.Registered.SourceDenials.next_iff
#print axioms JsProof.JSCert.Registered.SourceDenials.advance_iff
#print axioms JsProof.JSCert.Registered.SourceDenials.session_iff
#print axioms JsProof.JSCert.Registered.SourceRefusal.evidence_iff
#print axioms JsProof.JSCert.Registered.SourceRefusal.preempted
#print axioms JsProof.JSCert.Registered.SourceRefusal.file
