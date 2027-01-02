import JModelIteratorDraftMetadata
import JModelIteratorDraftConstruct
import JModelIteratorDraftFile
import JModelIteratorReceipt
import JModelIteratorReturn
import JModelIteratorDispose
import JModelIteratorPropertyAccess
import JModelIteratorPropsDiscover
import JModelIteratorPropsMetadata
import JModelIteratorPropsElements
import JModelIteratorPropsIdentity
import JModelIteratorPropsRecord
import JModelIteratorPropsInspect
import JModelIteratorPropsCallback
import JModelIteratorPropsDispose
import JModelIteratorPropsAccessor
import JModelIteratorPropsReject
import JModelIteratorPropsConvert
import JModelIteratorPropsWrite
import JModelIteratorPropsFile

#print axioms JsProof.JSCert.Registered.IteratorProposal.allowed
#print axioms JsProof.JSCert.Registered.IteratorProposal.metadata_iff
#print axioms JsProof.JSCert.Registered.IteratorProposal.available
#print axioms JsProof.JSCert.Registered.IteratorProposal.verifies_iff
#print axioms JsProof.JSCert.Registered.IteratorProposal.lookup
#print axioms JsProof.JSCert.Registered.IteratorProposal.construct_run
#print axioms JsProof.JSCert.Registered.IteratorProposal.construct_iff
#print axioms JsProof.JSCert.Registered.IteratorProposal.tested_iff
#print axioms JsProof.JSCert.Registered.IteratorProposal.checked_iff
#print axioms JsProof.JSCert.Registered.IteratorProposal.file
#print axioms JsProof.JSCert.Registered.IteratorReceipt.result_iff
#print axioms JsProof.JSCert.Registered.IteratorReceipt.saved
#print axioms JsProof.JSCert.Registered.IteratorReceipt.bind
#print axioms JsProof.JSCert.Registered.IteratorReceipt.step
#print axioms JsProof.JSCert.Registered.IteratorReceipt.load
#print axioms JsProof.JSCert.Registered.IteratorReceipt.replace
#print axioms JsProof.JSCert.Registered.IteratorReceipt.pull
#print axioms JsProof.JSCert.Registered.IteratorReceipt.guardStep
#print axioms JsProof.JSCert.Registered.IteratorReceipt.require
#print axioms JsProof.JSCert.Registered.IteratorReceipt.then_eq
#print axioms JsProof.JSCert.Registered.IteratorReturn.optional_eq
#print axioms JsProof.JSCert.Registered.IteratorReturn.invoke_eq
#print axioms JsProof.JSCert.Registered.IteratorReturn.invoked
#print axioms JsProof.JSCert.Registered.IteratorReturn.close_eq
#print axioms JsProof.JSCert.Registered.IteratorReturn.dispose_eq
#print axioms JsProof.JSCert.Registered.IteratorReturn.close_iff
#print axioms JsProof.JSCert.Registered.IteratorReturn.dispose_iff
#print axioms JsProof.JSCert.Registered.IteratorReturn.pending
#print axioms JsProof.JSCert.Registered.IteratorReturn.primitive
#print axioms JsProof.JSCert.Registered.IteratorReturn.abrupt
#print axioms JsProof.JSCert.Registered.IteratorProperty.load_eq
#print axioms JsProof.JSCert.Registered.IteratorProperty.assign_eq
#print axioms JsProof.JSCert.Registered.IteratorProperty.loaded
#print axioms JsProof.JSCert.Registered.IteratorProperty.assigned
#print axioms JsProof.JSCert.Registered.IteratorClients.array_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.discovery
#print axioms JsProof.JSCert.Registered.IteratorClients.method_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.resolved
#print axioms JsProof.JSCert.Registered.IteratorClients.verified
#print axioms JsProof.JSCert.Registered.IteratorClients.verify_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.from_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.metadata_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.callable_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.elements_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.count
#print axioms JsProof.JSCert.Registered.IteratorClients.every
#print axioms JsProof.JSCert.Registered.IteratorClients.visited
#print axioms JsProof.JSCert.Registered.IteratorClients.visit_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.visit_prefix
#print axioms JsProof.JSCert.Registered.IteratorClients.compare_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.identity_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.pointwise
#print axioms JsProof.JSCert.Registered.IteratorClients.record_iff
#print axioms JsProof.JSCert.Registered.IteratorClients.record_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.check_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.claims_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.inspect_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.setup_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.called_once
#print axioms JsProof.JSCert.Registered.IteratorClients.observeDispose_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.returned_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.calls_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.accessors_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.observeAccessor_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.observed
#print axioms JsProof.JSCert.Registered.IteratorClients.attempt_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.trials_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.rejected_iff
#print axioms JsProof.JSCert.Registered.IteratorClients.trial_cut
#print axioms JsProof.JSCert.Registered.IteratorClients.concatenate_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.readBack_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.existing_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.child_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.write_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.write_iff
#print axioms JsProof.JSCert.Registered.IteratorClients.code_eq
#print axioms JsProof.JSCert.Registered.IteratorClients.completed_iff
#print axioms JsProof.JSCert.Registered.IteratorClients.accepted
#print axioms JsProof.JSCert.Registered.IteratorClients.flags
#print axioms JsProof.JSCert.Registered.IteratorClients.unique
#print axioms JsProof.JSCert.Registered.IteratorClients.file
