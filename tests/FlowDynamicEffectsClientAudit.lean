import JModelModuleIntrinsicHeap
import JModelModuleIntrinsicCreate
import JModelModuleIntrinsicChecks
import JModelModuleIntrinsic
import JModelModuleAbruptBoundary
import JModelModuleAbruptCatch
import JModelModuleAbruptArgument
import JModelModuleDelegatedPull
import JModelModuleDelegatedDrive
import JModelModuleDelegatedRun
import JModelModuleDelegated

#print axioms JsProof.JSCert.Registered.IntrinsicHeap.load_iff
#print axioms JsProof.JSCert.Registered.IntrinsicHeap.allocate_iff
#print axioms JsProof.JSCert.Registered.IntrinsicHeap.assign_iff
#print axioms JsProof.JSCert.Registered.IntrinsicHeap.replacement
#print axioms JsProof.JSCert.Registered.IntrinsicHeap.changed
#print axioms JsProof.JSCert.Registered.IntrinsicCreate.intrinsic
#print axioms JsProof.JSCert.Registered.IntrinsicCreate.alternative
#print axioms JsProof.JSCert.Registered.IntrinsicCreate.exclusive
#print axioms JsProof.JSCert.Registered.IntrinsicCreate.opened
#print axioms JsProof.JSCert.Registered.IntrinsicCreate.opened_iff
#print axioms JsProof.JSCert.Registered.IntrinsicChecks.ask_eq
#print axioms JsProof.JSCert.Registered.IntrinsicChecks.method_eq
#print axioms JsProof.JSCert.Registered.IntrinsicChecks.audit_eq
#print axioms JsProof.JSCert.Registered.IntrinsicChecks.audit_iff
#print axioms JsProof.JSCert.Registered.IntrinsicChecks.script_iff
#print axioms JsProof.JSCert.Registered.IntrinsicFile.evidence_iff
#print axioms JsProof.JSCert.Registered.IntrinsicFile.file
#print axioms JsProof.JSCert.Registered.IntrinsicFile.separated
#print axioms JsProof.JSCert.Registered.AbruptBoundary.proceed_eq
#print axioms JsProof.JSCert.Registered.AbruptBoundary.stopped
#print axioms JsProof.JSCert.Registered.AbruptBoundary.forwarded
#print axioms JsProof.JSCert.Registered.AbruptBoundary.getter_eq
#print axioms JsProof.JSCert.Registered.AbruptBoundary.reference_eq
#print axioms JsProof.JSCert.Registered.AbruptCatch.setup_eq
#print axioms JsProof.JSCert.Registered.AbruptCatch.accept_eq
#print axioms JsProof.JSCert.Registered.AbruptCatch.execute_eq
#print axioms JsProof.JSCert.Registered.AbruptCatch.execute_iff
#print axioms JsProof.JSCert.Registered.AbruptFile.setup_iff
#print axioms JsProof.JSCert.Registered.AbruptFile.distinct
#print axioms JsProof.JSCert.Registered.AbruptFile.stages
#print axioms JsProof.JSCert.Registered.AbruptFile.synchronous
#print axioms JsProof.JSCert.Registered.AbruptFile.evidence_iff
#print axioms JsProof.JSCert.Registered.AbruptFile.file
#print axioms JsProof.JSCert.Registered.DelegatedPull.send_iff
#print axioms JsProof.JSCert.Registered.DelegatedPull.advance_iff
#print axioms JsProof.JSCert.Registered.DelegatedPull.dispatch_iff
#print axioms JsProof.JSCert.Registered.DelegatedDrive.install_iff
#print axioms JsProof.JSCert.Registered.DelegatedDrive.invoke_iff
#print axioms JsProof.JSCert.Registered.DelegatedDrive.next_iff
#print axioms JsProof.JSCert.Registered.DelegatedDrive.command_iff
#print axioms JsProof.JSCert.Registered.DelegatedRun.cons
#print axioms JsProof.JSCert.Registered.DelegatedRun.walk_iff
#print axioms JsProof.JSCert.Registered.DelegatedRun.append
#print axioms JsProof.JSCert.Registered.DelegatedRun.dispatch
#print axioms JsProof.JSCert.Registered.DelegatedRun.after_end
#print axioms JsProof.JSCert.Registered.DelegatedFile.reader_iff
#print axioms JsProof.JSCert.Registered.DelegatedFile.dormant_iff
#print axioms JsProof.JSCert.Registered.DelegatedFile.file
#print axioms JsProof.JSCert.Registered.DelegatedFile.operands
#print axioms JsProof.JSCert.Registered.DelegatedFile.all_yielded
#print axioms JsProof.JSCert.Registered.DelegatedFile.next_iff
